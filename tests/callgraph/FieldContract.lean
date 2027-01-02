import Solver.CallGraph.FieldContract

open Solver.CallGraph Solver.CallGraph.Field Solver.Core

namespace B4

def slot : FieldId := ⟨"Operations", 16⟩

structure Callback where
  cost : Nat
  store : Option Nat
  delta : Nat

/-- Input and output track a return value and an outstanding resource count. -/
def contract : FieldContract slot Callback (Nat × Nat) where
  width := 8
  ready c := 0 < c.cost
  invoke _ c a b n writes :=
    b = (a.1 + 1, a.2 + c.delta) ∧ n = c.cost ∧ ∀ i, writes i ↔ c.store = some i
  pre a := 0 < a.2
  post a b := b.1 = a.1 + 1
  stepBound := 7
  footprint _ := False
  balance a b := a.2 = b.2

def first : Callback := ⟨3, none, 0⟩
def second : Callback := ⟨5, none, 0⟩
def plugin : Callback := ⟨7, none, 0⟩

def initial : Write Callback := ⟨.relocation, 1, some slot, 8, some first⟩
def update : Write Callback := ⟨.store, 2, some slot, 8, some second⟩
def other : Write Callback := ⟨.memcpy, 3, some ⟨"Operations", 0⟩, 16, none⟩
def register : Write Callback := ⟨.initializer, 4, some slot, 8, some plugin⟩

def base : World Callback := ⟨[initial, other, update], [initial, update]⟩
def delta : World Callback := ⟨[other, register], [register]⟩

theorem accepts {w : World Callback} {c : Callback}
    (ok : 0 < c.cost ∧ c.cost ≤ 7 ∧ c.store = none ∧ c.delta = 0) :
    Satisfies contract w c := by
  refine ⟨ok.1, ?_⟩
  rintro _ _ a _ _ writes _ ⟨rfl, rfl, footprint⟩
  exact ⟨rfl, ok.2.1, fun i h => by
    have hit := (footprint i).mp h
    rw [ok.2.2.1] at hit
    contradiction, by simp [contract, ok.2.2.2]⟩

theorem baseInv : WorldInv contract base := by
  refine ⟨by decide, rfl, ?_⟩
  intro e he
  change e ∈ [initial, update] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨rfl, rfl, first, rfl, accepts (by decide)⟩
  · exact ⟨rfl, rfl, second, rfl, accepts (by decide)⟩

theorem extension : WorldExtension contract base delta := by
  refine ⟨rfl, ?_⟩
  intro e he
  have h : e = register := List.mem_singleton.mp he
  subst e
  exact ⟨rfl, rfl, plugin, rfl, accepts (by decide)⟩

def reader : FieldId := ⟨"Operations", 16⟩

variable {P : Platform} {M : MachineSemantics P} {init s : MachineState P}
  {read : MachineState P → Nat → FieldId → Option Callback} {i : Nat} {c : Callback}

theorem dispatch (bound : Binding contract base M init read)
    (reach : Reachable M init s) (load : read s i reader = some c) :
    Satisfies contract base c :=
  writer_coverage baseInv bound reach rfl load

theorem linked {d : World Callback} (link : WorldExtension contract base d)
    (bound : Binding contract (base.link d) M init read)
    (reach : Reachable M init s) (load : read s i reader = some c) :
    Satisfies contract (base.link d) c :=
  writer_coverage (link.preserve baseInv) bound reach rfl load

/-- An ops table in the memory component of the core machine. A step
publishes a writer to one receiver or leaves that receiver unchanged. -/
def platform : Platform :=
  ⟨.x86_64, .sc, Unit, Unit, Unit, Unit, Nat → FieldId → Option Callback,
    Unit, Unit, Unit, Unit⟩

def boot : MachineState platform :=
  ⟨fun _ => ⟨(), (), (), ()⟩, fun _ => 0,
    fun _ g => if g = slot then some first else none, fun _ => (), (), (), ()⟩

def table (a : MachineState platform) : Nat → FieldId → Option Callback := a.memorySys

def publish (a : MachineState platform) (i : Nat) (e : Write Callback) :
    MachineState platform :=
  { a with memorySys := fun j g =>
      if i = j ∧ e.touches g 8 then e.value else table a j g }

def machine (w : World Callback) : MachineSemantics platform where
  step a _ b := ∃ i e, e ∈ w.effects ∧ b = publish a i e

theorem tableBinding {w : World Callback} (start : initial ∈ w.effects) :
    Binding contract w (machine w) boot table := by
  constructor
  · intro i x hit
    change some first = some x at hit
    exact ⟨initial, start, rfl, hit⟩
  rintro a _ _ _ ⟨i, e, mem, rfl⟩ j x hit
  change (if i = j ∧ e.touches slot 8 then e.value else table a j slot) = some x at hit
  split at hit
  · rename_i h
    exact .inr ⟨e, mem, h.2, hit⟩
  exact .inl hit

theorem baseDispatch {a : MachineState platform}
    (reach : Reachable (machine base) boot a) (hit : table a i reader = some c) :
    Satisfies contract base c :=
  dispatch (tableBinding (by simp [base])) reach hit

theorem newCallback : Satisfies contract (base.link delta) plugin := by
  have publishNew : (machine (base.link delta)).step boot .tau (publish boot 0 register) :=
    ⟨0, register, by simp [World.link, delta], rfl⟩
  exact linked extension (tableBinding (by simp [World.link, base]))
    ((Reachable.refl boot).step publishNew) (i := 0) rfl

theorem run (a : Nat × Nat) (pre : 0 < a.2) :
    ∃ b n writes, contract.invoke (base.link delta) plugin a b n writes ∧
      b.1 = a.1 + 1 ∧ n ≤ 7 ∧ (∀ i, ¬ writes i) ∧ a.2 = b.2 := by
  have call : contract.invoke (base.link delta) plugin a (a.1+1, a.2) 7 (fun _ => False) :=
    ⟨rfl, rfl, by simp [plugin]⟩
  exact ⟨_, _, _, call, newCallback.2 _ (fun _ h => h) _ _ _ _ pre call⟩

end B4
