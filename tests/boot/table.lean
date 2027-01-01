import Solver.EndToEnd.LinkedTable

/-! Two initialisation routines called through a table of self-relative pointers
in a real ELF64 byte string. The second routine faults unless the first has run.
All composition premises are proved for the accepted order. -/
namespace TableCheck
open Solver.Core Solver.Machine.Image Solver.EndToEnd.LinkedTable

def word (n v : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

/-- One read-only segment at `0x1000` holding two 32-bit offsets. -/
def elf (first second : Nat) : ByteArray :=
  ⟨([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    word 2 2 ++ word 2 0 ++ word 4 1 ++ word 8 0x10 ++ word 8 64 ++ word 8 0 ++
    word 4 0 ++ word 2 64 ++ word 2 56 ++ word 2 1 ++ List.replicate 6 0 ++
    word 4 1 ++ word 4 4 ++ word 8 120 ++ word 8 0x1000 ++ word 8 0x1000 ++
    word 8 8 ++ word 8 8 ++ word 8 1 ++
    word 4 first ++ word 4 second : List UInt8).toArray⟩

/-- Offsets selecting `0x2000` and then `0x3000`. -/
def linked : ByteArray := elf 0x1000 0x1ffc

/-- The same routines in the opposite order. -/
def reversed : ByteArray := elf 0x2000 0x0ffc

def layout : Layout := ⟨0x1000, 4, 4, 2, selfRelative⟩

def summary (a : Nat) : Option (Summary Nat) :=
  if a = 0x2000 then some ⟨[], [], [1]⟩
  else if a = 0x3000 then some ⟨[1], [], [2]⟩
  else none

def all : Nat → Bool := fun _ => true

def accepts (file : ByteArray) (L : Layout) : Option (List Nat) :=
  (parse file false).bind fun img => check img all L summary []

/- The linked order is accepted; the reversed order, a table which runs past the
image and an unknown target are not. A negative offset points backwards. -/
/-- info: (some [2, 1], none, none, none, 4080) -/
#guard_msgs in
#eval (accepts linked layout, accepts reversed layout,
  accepts linked { layout with count := 3 }, accepts (elf 0x1001 0x1ffc) layout,
  selfRelative 0x1000 [0xf0, 0xff, 0xff, 0xff])

/-- Program counter, table index and the facts established so far. -/
abbrev Regs := Nat × Nat × List Nat

def platform : Platform :=
  ⟨.custom "test", .sequential, Regs, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

def regs (s : MachineState platform) : Regs := (s.cpus (0 : Nat)).arch
def pc (s : MachineState platform) : Nat := (regs s).1
def index (s : MachineState platform) : Nat := (regs s).2.1

/-- The caller loads the next slot from memory; each routine returns to it. -/
def next (m : PhysicalMemory) : Regs → Option Regs
  | (at_, i, done) =>
    if at_ = 0x10 then if i < 2 then some (layout.load m i, i, done) else none
    else if at_ = 0x2000 then some (0x10, i + 1, 1 :: done)
    else if at_ = 0x3000 then
      some (if 1 ∈ done then (0x10, i + 1, 2 :: done) else (0xbad, i, done))
    else none

def machine : MachineSemantics platform where
  step s _ t := next s.memory (regs s) = some (regs t) ∧ t.memory = s.memory

def holds (f : Nat) (s : MachineState platform) : Prop := f ∈ (regs s).2.2

def calling (resume : MachineState platform → Prop) (s : MachineState platform) : Prop :=
  ∀ t, pc t = 0x10 → index t = index s + 1 →
    (∀ f, holds f s → holds f t) → resume t

def atSlot (i : Nat) (s : MachineState platform) : Prop := pc s = 0x10 ∧ index s = i

def Safe (s : MachineState platform) : Prop := pc s ≠ 0xbad

def callee (init : MachineState platform) (a : Nat) (σ : Summary Nat)
    (found : summary a = some σ) :
    Callee machine init pc calling holds Safe a σ where
  inside held resume s := pc s = a ∧ calling resume s ∧ Facts holds held s
  enter _ _ _ _ entry call facts := ⟨entry, call, facts⟩
  safe _ _ s h := by
    unfold Safe
    unfold summary at found
    rw [h.1]
    split at found
    · omega
    split at found
    · omega
    contradiction
  step held resume s _ t needs _ h step := by
    obtain ⟨entry, call, facts⟩ := h
    have move := step.1
    unfold summary at found
    unfold pc at entry
    rcases hr : regs s with ⟨p, i, done⟩
    rw [hr] at entry move
    change p = a at entry
    subst entry
    refine Or.inr ?_
    have finish (f : Nat) (new : regs t = (0x10, i + 1, f :: done)) (gives : σ.gives = [f]) :
        resume t ∧ Facts holds (σ.after held) t := by
      refine ⟨call t (by simp [pc, new]) (by simp [index, new, hr])
        (fun g old => ?_), fun g mem => ?_⟩
      · unfold holds at old ⊢
        rw [hr] at old
        rw [new]
        exact List.mem_cons_of_mem _ old
      · unfold holds
        rw [new]
        simp only [Summary.after, gives, List.singleton_append, List.mem_cons,
          List.mem_filter] at mem
        rcases mem with rfl | ⟨old, _⟩
        · exact List.mem_cons_self ..
        have kept := facts g old
        unfold holds at kept
        rw [hr] at kept
        exact List.mem_cons_of_mem _ kept
    split at found
    · rename_i eq
      cases found
      subst eq
      exact finish 1 (Option.some.inj move).symm rfl
    split at found
    · rename_i eq
      cases found
      subst eq
      have ready : 1 ∈ done := by
        have kept := facts 1 (needs 1 (List.mem_singleton.mpr rfl))
        unfold holds at kept
        rwa [hr] at kept
      simp only [next, ready, ite_true] at move
      exact finish 2 (Option.some.inj move).symm rfl
    contradiction

theorem linked_safe {img : Image} {before : PhysicalMemory} {init : MachineState platform}
    (parsed : parse linked false = some img)
    (ok : check img all layout summary [] = some [2, 1])
    (memory : init.memory = load img before) (start : atSlot 0 init) :
    ∀ s, Reachable machine init s → Safe s := by
  refine elf_table_safety (calling := calling) (holds := holds) (at_ := atSlot)
    parsed ok memory ?_ (callee init) start (fun _ h => by cases h) ?_ ?_ ?_
  · rintro s l t _ ⟨_, same⟩ a b _
    rw [same]
  · rintro i held s _ t lt _ ⟨here, slot⟩ facts ⟨move, _⟩
    unfold pc at here
    unfold index at slot
    rcases hr : regs s with ⟨p, j, done⟩
    rw [hr] at here slot move
    change p = 0x10 at here
    change j = i at slot
    subst here slot
    have bound : j < 2 := lt
    simp only [next, bound, ite_true] at move
    have new := (Option.some.inj move).symm
    refine Or.inr ⟨by simp [pc, new], fun u back ix keep => ?_, fun f mem => ?_⟩
    · refine ⟨back, ?_⟩
      rw [ix]
      simp [index, new]
    · have old := facts f mem
      unfold holds at old ⊢
      rw [hr] at old
      rw [new]
      exact old
  · intro i s h
    unfold Safe
    rw [h.1]
    decide
  · intro h _ done _ s ⟨_, steps⟩
    cases steps with
    | refl =>
      unfold Safe
      rw [done.1]
      decide
    | step first _ =>
      have move := first.1
      have here := done.1
      have slot := done.2
      unfold pc at here
      unfold index at slot
      rcases hr : regs h with ⟨p, j, fs⟩
      rw [hr] at here slot move
      change p = 0x10 at here
      change j = 2 at slot
      subst here slot
      simp [next] at move

end TableCheck
