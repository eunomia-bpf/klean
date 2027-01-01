import Solver.Core

/-! Every processor increments a private counter, then publishes it to its own
byte and clears the counter. Interleavings reach states with any subset of the
processors between the two steps. Reduced executions only visit states with all
counters clear, so the byte invariant needs no such case split. -/
namespace ReductionCheck
open Solver.Core

abbrev platform : Platform :=
  ⟨.custom "test", .sc, Nat, Bool, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

abbrev State := MachineState platform

/-- The control flag records that the increment has run. -/
def next (_ : CpuId) (r : Registers platform) (_ : Label) (r' : Registers platform) : Prop :=
  r.2 = false ∧ r' = (r.1 + 1, true)

def publish (c : CpuId) (s : State) : State :=
  { setRegisters (P := platform) c (0, false) s with
    memory := fun a => if a = UInt64.ofNat c then UInt8.ofNat (registers c s).1
      else s.memory a }

def commit (c : CpuId) : LabelledStep platform :=
  fun s _ t => (registers c s).2 = true ∧ t = publish c s

def env : LabelledStep platform := fun _ _ _ => False

def machine := interleaved next commit env

theorem frames (c d : CpuId) (ne : c ≠ d) : Frames c (commit d) := by
  have same : ∀ (v : Registers platform) s,
      registers d (setRegisters c v s) = registers d s := by
    intro v s
    simp [registers, setRegisters, Ne.symm ne]
  constructor
  · rintro s l t ⟨_, rfl⟩
    simp [publish, registers, setRegisters, ne]
  · rintro s l t v ⟨ready, rfl⟩
    refine ⟨by rwa [same], ?_⟩
    unfold publish
    rw [same]
    unfold setRegisters
    congr 1
    funext e
    by_cases hc : e = c
    · subst hc; simp [ne]
    · by_cases hd : e = d <;> simp [hc, hd, Ne.symm ne]

def movers (init : State) : Movers machine init (Option CpuId) :=
  .ofPrivate next commit env init frames fun _ =>
    ⟨fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩

def Bit (s : State) : Prop := ∀ a, s.memory a = 0 ∨ s.memory a = 1
def Clear (s : State) : Prop := ∀ c, registers c s = (0, false)

theorem block {init : State} {c : CpuId} {s t : State}
    (start : registers c s = (0, false))
    (run : Chain ((movers init).Own (some c)) s t) :
    t = s ∨ t = setRegisters (P := platform) c (1, true) s := by
  cases run with
  | refl => exact .inl rfl
  | head first rest =>
      obtain ⟨_, v, ⟨_, value⟩, eq⟩ := first
      rw [start] at value
      subst value eq
      cases rest with
      | refl => exact .inr rfl
      | head second _ =>
          obtain ⟨_, _, ⟨idle, _⟩, _⟩ := second
          simp at idle

theorem bit_safe {init : State} (clear : Clear init) (bit : Bit init) :
    ∀ s, Reachable machine init s → Bit s := by
  refine (movers init).reduced_safety ?_ ?_
  · intro s reach
    have inv : Clear s ∧ Bit s := by
      refine Reachable.invariant_induction (Inv := fun s => Clear s ∧ Bit s)
        ⟨clear, bit⟩ ?_ s reach
      rintro s l u ⟨clear, bit⟩ ⟨a, t, run, last⟩
      cases a with
      | none => exact last.elim
      | some c =>
        obtain ⟨ready, rfl⟩ := last
        rcases block (clear c) run with rfl | rfl
        · rw [clear c] at ready
          simp at ready
        · refine ⟨fun d => ?_, fun a => ?_⟩
          · by_cases h : d = c
            · subst h; simp [publish, registers, setRegisters]
            · have := clear d
              simpa [publish, registers, setRegisters, h] using this
          · simp only [publish, registers_set]
            split
            · exact .inr rfl
            · exact bit a
    exact inv.2
  · rintro a s l t _ move bit
    cases a with
    | none => exact move.elim
    | some c =>
      obtain ⟨v, _, rfl⟩ := move
      exact bit

end ReductionCheck
