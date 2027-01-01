import Solver.Machine.Image

/-!
Calls through a table of code pointers stored in a linked image. The targets are
decoded from the sealed bytes of the image, so the call graph is not supplied
separately from the binary. Each target is verified once against its summary:
the facts it needs, the facts it may invalidate and the facts it establishes.
The checker runs the summaries in table order.

The slot layout, the pointer encoding, the calling convention and the meaning of
facts are parameters. Termination of the targets is not claimed.
-/
namespace Solver.EndToEnd.LinkedTable
open Solver.Core Solver.Machine.Image

/-- `count` slots of `width` bytes, `stride` bytes apart. `target` turns a slot
address and its bytes into a code address. -/
structure Layout where
  base : Nat
  stride : Nat
  width : Nat
  count : Nat
  target : Nat → List UInt8 → Nat

def Layout.slot (L : Layout) (i : Nat) : Nat := L.base + i * L.stride

/-- The code address a processor obtains from slot `i` of the current memory. -/
def Layout.load (L : Layout) (m : PhysicalMemory) (i : Nat) : Nat :=
  L.target (L.slot i) (fetch m (L.slot i) L.width)

def unsigned : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * unsigned rest

/-- A little-endian absolute pointer. -/
def absolute (_slot : Nat) (bytes : List UInt8) : Nat := unsigned bytes

/-- A little-endian two's-complement offset from the slot itself, as produced by
a PC-relative data relocation. Addresses are 64 bits wide. -/
def selfRelative (slot : Nat) (bytes : List UInt8) : Nat :=
  let v := unsigned bytes
  let bits := 8 * bytes.length
  (slot + v + if v.testBit (bits - 1) then 2 ^ 64 - 2 ^ bits else 0) % 2 ^ 64

/-- Targets of the `n` slots from `i`; `none` if a slot is not fixed by the image. -/
def slots (img : Image) (keep : Nat → Bool) (L : Layout) (i : Nat) : Nat → Option (List Nat)
  | 0 => some []
  | n + 1 => do
    let bytes ← window img keep (L.slot i) L.width
    let rest ← slots img keep L (i + 1) n
    return L.target (L.slot i) bytes :: rest

private theorem slots_sound {img : Image} {keep : Nat → Bool} {L : Layout}
    {m : PhysicalMemory} (stable : Sealed img keep m) {i n : Nat} {ts : List Nat}
    (read : slots img keep L i n = some ts) :
    ts.length = n ∧ ∀ k, k < n → ts[k]? = some (L.load m (i + k)) := by
  induction n generalizing i ts with
  | zero => cases read; exact ⟨rfl, fun _ h => by omega⟩
  | succ n ih =>
    simp only [slots, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨bytes, win, rest, tail, eq⟩ := read
    cases eq
    obtain ⟨len, each⟩ := ih tail
    refine ⟨by simp [len], fun k lt => ?_⟩
    cases k with
    | zero => simp [Layout.load, stable.fetch_eq win]
    | succ k =>
      have shift : i + 1 + k = i + (k + 1) := by omega
      simpa [shift] using each k (by omega)

structure Summary (α : Type) where
  needs : List α
  drops : List α
  gives : List α

variable {α : Type} [BEq α]

def Summary.after (σ : Summary α) (held : List α) : List α :=
  σ.gives ++ held.filter fun f => !σ.drops.contains f

/-- Run the summaries of the targets in order. An unknown target or a missing
precondition rejects the table. -/
def walk (summary : Nat → Option (Summary α)) : List Nat → List α → Option (List α)
  | [], held => some held
  | a :: rest, held =>
    match summary a with
    | none => none
    | some σ => if σ.needs.all held.contains then walk summary rest (σ.after held) else none

/-- Read the table from the image and walk it from the facts `first`. -/
def check (img : Image) (keep : Nat → Bool) (L : Layout)
    (summary : Nat → Option (Summary α)) (first : List α) : Option (List α) :=
  (slots img keep L 0 L.count).bind fun ts => walk summary ts first

private theorem walk_sound [LawfulBEq α] {summary : Nat → Option (Summary α)}
    {ts : List Nat} {first out : List α} (ok : walk summary ts first = some out) :
    ∃ held : Nat → List α, held 0 = first ∧ held ts.length = out ∧
      ∀ i a, ts[i]? = some a → ∃ σ, summary a = some σ ∧
        (∀ f ∈ σ.needs, f ∈ held i) ∧ held (i + 1) = σ.after (held i) := by
  induction ts generalizing first with
  | nil =>
    cases ok
    exact ⟨fun _ => _, rfl, rfl, fun i a h => by simp at h⟩
  | cons a rest ih =>
    unfold walk at ok
    split at ok
    · contradiction
    rename_i σ found
    split at ok
    case isFalse => contradiction
    rename_i met
    obtain ⟨held, zero, last, each⟩ := ih ok
    refine ⟨fun n => Nat.casesOn n first held, rfl, last, fun i b at_ => ?_⟩
    cases i with
    | zero =>
      cases Option.some.inj at_
      exact ⟨σ, found, fun f mem => List.contains_iff_mem.mp (List.all_eq_true.mp met f mem),
        zero⟩
    | succ i => exact each i b at_

def Facts {P : Platform} (holds : α → MachineState P → Prop) (held : List α)
    (s : MachineState P) : Prop :=
  ∀ f ∈ held, holds f s

/-- The proof obligation of one target, independent of the tables which name it.
`calling resume s` says that in `s` a return resumes in `resume`. -/
structure Callee {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (pc : MachineState P → Nat)
    (calling : (MachineState P → Prop) → MachineState P → Prop)
    (holds : α → MachineState P → Prop) (Safe : MachineState P → Prop)
    (entry : Nat) (σ : Summary α) where
  inside : List α → (MachineState P → Prop) → MachineState P → Prop
  enter : ∀ held resume s, (∀ f ∈ σ.needs, f ∈ held) → pc s = entry →
    calling resume s → Facts holds held s → inside held resume s
  step : ∀ held resume s l t, (∀ f ∈ σ.needs, f ∈ held) → Reachable M init s →
    inside held resume s → M.step s l t →
    inside held resume t ∨ (resume t ∧ Facts holds (σ.after held) t)
  safe : ∀ held resume s, inside held resume s → Safe s

/-- Every slot of an accepted table holds a summarised target in every reachable
state, whatever index the program computes. -/
theorem load_certified [LawfulBEq α] {P : Platform} {M : MachineSemantics P}
    {init : MachineState P} {img : Image} {keep : Nat → Bool} {L : Layout}
    {summary : Nat → Option (Summary α)} {first out : List α}
    (ok : check img keep L summary first = some out)
    (loaded : Sealed img keep init.memory) (protects : Protects M init img keep)
    {s : MachineState P} (reach : Reachable M init s) {i : Nat} (lt : i < L.count) :
    ∃ σ, summary (L.load s.memory i) = some σ := by
  obtain ⟨ts, read, walked⟩ := Option.bind_eq_some_iff.mp ok
  have at_ := (slots_sound (protects.reachable loaded s reach) read).2 i lt
  rw [Nat.zero_add] at at_
  obtain ⟨_, _, _, each⟩ := walk_sound walked
  obtain ⟨σ, found, _⟩ := each i _ at_
  exact ⟨σ, found⟩

/-- Compose the targets of a linked table into one safety theorem. `at_ i` is the
caller about to dispatch slot `i`. Once all slots have run, the facts computed
by the checker hold and `body` proves the remaining execution. -/
theorem table_safety [LawfulBEq α] {P : Platform} {M : MachineSemantics P}
    {init : MachineState P} {img : Image} {keep : Nat → Bool} {L : Layout}
    {summary : Nat → Option (Summary α)} {first out : List α}
    {pc : MachineState P → Nat}
    {calling : (MachineState P → Prop) → MachineState P → Prop}
    {holds : α → MachineState P → Prop} {Safe : MachineState P → Prop}
    {at_ : Nat → MachineState P → Prop}
    (ok : check img keep L summary first = some out)
    (loaded : Sealed img keep init.memory) (protects : Protects M init img keep)
    (callees : ∀ a σ, summary a = some σ → Callee M init pc calling holds Safe a σ)
    (start : at_ 0 init) (facts : Facts holds first init)
    (caller : ∀ i held s l t, i < L.count → Reachable M init s → at_ i s →
      Facts holds held s → M.step s l t →
      (at_ i t ∧ Facts holds held t) ∨
      (pc t = L.load s.memory i ∧ calling (at_ (i + 1)) t ∧ Facts holds held t))
    (early : ∀ i s, at_ i s → Safe s)
    (body : ∀ h, Reachable M init h → at_ L.count h → Facts holds out h →
      ∀ s, Reachable M h s → Safe s) :
    ∀ s, Reachable M init s → Safe s := by
  obtain ⟨ts, read, walked⟩ := Option.bind_eq_some_iff.mp ok
  have code := protects.reachable loaded
  have length := (slots_sound loaded read).1
  obtain ⟨held, zero, last, each⟩ := walk_sound walked
  rw [length] at last
  let Inv (s : MachineState P) : Prop := Reachable M init s ∧
    ((∃ i, i ≤ L.count ∧ at_ i s ∧ Facts holds (held i) s) ∨
      (∃ i a σ, ∃ found : summary a = some σ, i < L.count ∧
        (∀ f ∈ σ.needs, f ∈ held i) ∧ held (i + 1) = σ.after (held i) ∧
        (callees a σ found).inside (held i) (at_ (i + 1)) s) ∨
      ∃ h, Reachable M init h ∧ at_ L.count h ∧ Facts holds out h ∧ Reachable M h s)
  have all : ∀ s, Reachable M init s → Inv s := by
    apply Reachable.invariant_induction
    · exact ⟨.refl _, Or.inl ⟨0, Nat.zero_le _, start, zero ▸ facts⟩⟩
    rintro s l t ⟨hr, inv⟩ step
    refine ⟨hr.step step, ?_⟩
    rcases inv with ⟨i, le, here, known⟩ | ⟨i, a, σ, found, lt, needs, next, inside⟩ |
      ⟨h, reached, done, known, rest⟩
    · rcases Nat.lt_or_eq_of_le le with lt | rfl
      · rcases caller i _ s l t lt hr here known step with ⟨stays, kept⟩ | ⟨target, call, kept⟩
        · exact Or.inl ⟨i, le, stays, kept⟩
        have slot := (slots_sound (code s hr) read).2 i lt
        rw [Nat.zero_add] at slot
        obtain ⟨σ, found, needs, next⟩ := each i _ slot
        exact Or.inr (Or.inl ⟨i, _, σ, found, lt, needs, next,
          (callees _ σ found).enter _ _ t needs target call kept⟩)
      · rw [last] at known
        exact Or.inr (Or.inr ⟨s, hr, here, known, (Reachable.refl s).step step⟩)
    · rcases (callees a σ found).step _ _ s l t needs hr inside step with again | ⟨back, made⟩
      · exact Or.inr (Or.inl ⟨i, a, σ, found, lt, needs, next, again⟩)
      · exact Or.inl ⟨i + 1, lt, back, next ▸ made⟩
    · exact Or.inr (Or.inr ⟨h, reached, done, known, rest.step step⟩)
  intro s reach
  rcases (all s reach).2 with ⟨i, _, here, _⟩ | ⟨_, a, σ, found, _, _, _, inside⟩ |
    ⟨h, reached, done, known, rest⟩
  · exact early i s here
  · exact (callees a σ found).safe _ _ s inside
  · exact body h reached done known s rest

/-- The same composition from the ELF file: the table is read from the image
parsed from the linked bytes, and the loader copies exactly that image. -/
theorem elf_table_safety [LawfulBEq α] {P : Platform} {M : MachineSemantics P}
    {init : MachineState P} {file : ByteArray} {physical : Bool} {img : Image}
    {before : PhysicalMemory} {keep : Nat → Bool} {L : Layout}
    {summary : Nat → Option (Summary α)} {first out : List α}
    {pc : MachineState P → Nat}
    {calling : (MachineState P → Prop) → MachineState P → Prop}
    {holds : α → MachineState P → Prop} {Safe : MachineState P → Prop}
    {at_ : Nat → MachineState P → Prop}
    (parsed : parse file physical = some img)
    (ok : check img keep L summary first = some out)
    (memory : init.memory = load img before) (protects : Protects M init img keep)
    (callees : ∀ a σ, summary a = some σ → Callee M init pc calling holds Safe a σ)
    (start : at_ 0 init) (facts : Facts holds first init)
    (caller : ∀ i held s l t, i < L.count → Reachable M init s → at_ i s →
      Facts holds held s → M.step s l t →
      (at_ i t ∧ Facts holds held t) ∨
      (pc t = L.load s.memory i ∧ calling (at_ (i + 1)) t ∧ Facts holds held t))
    (early : ∀ i s, at_ i s → Safe s)
    (body : ∀ h, Reachable M init h → at_ L.count h → Facts holds out h →
      ∀ s, Reachable M h s → Safe s) :
    ∀ s, Reachable M init s → Safe s :=
  table_safety ok (memory ▸ (load_loaded (parse_check parsed) before).sealed keep)
    protects callees start facts caller early body

end Solver.EndToEnd.LinkedTable
