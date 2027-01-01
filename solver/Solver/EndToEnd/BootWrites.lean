import Solver.EndToEnd.Boot

/-!
Write protection of entry code, checked rather than assumed. The instruction set
reports the physical windows an instruction may store to; the checker requires
every window of every certified instruction to avoid the sealed bytes. The
remaining premise concerns only interference while control is inside the entry
code. Nothing is required of later layers, which may rewrite entry bytes.
-/
namespace Solver.EndToEnd.Boot
open Solver.Core Solver.Machine.Image

variable {P : Platform} {I : Isa P} (D : Domain I)

/-- A sound over-approximation of the physical bytes an instruction changes,
    as `(base, size)` windows. `none` rejects the instruction. -/
structure Footprint where
  writes : I.Insn → Nat → Nat → D.A → Option (List (Nat × Nat))
  sound : ∀ i pc len a ws s l t, writes i pc len a = some ws → I.pc s = pc →
    D.holds a s → I.retire i pc len s l t → ∀ p : UInt64,
    t.memory p ≠ s.memory p → ∃ w ∈ ws, w.1 ≤ p.toNat ∧ p.toNat < w.1 + w.2

/-- No byte of the window is sealed. A window apart from every segment is
    accepted without visiting its bytes. -/
def clear (img : Image) (keep : Nat → Bool) (w : Nat × Nat) : Bool :=
  (img.segments.all fun g =>
    decide (w.1 + w.2 ≤ g.base) || decide (g.base + g.size ≤ w.1)) ||
    (List.range w.2).all fun k => (sealedByte img keep (w.1 + k)).isNone

def checkWrites (F : Footprint D) (img : Image) (keep : Nat → Bool)
    (n : Nat × D.A) : Bool :=
  match window img keep n.1 I.span with
  | none => false
  | some bytes =>
    match I.decode bytes with
    | none => false
    | some (i, len) =>
      match F.writes i n.1 len n.2 with
      | none => false
      | some ws => ws.all (clear img keep)

/-- The image is well formed, the control-flow certificate is closed, and no
    certified instruction stores to a sealed byte. -/
def checkProtected (F : Footprint D) (img : Image) (keep : Nat → Bool)
    (reset : D.A) (c : Cert D) : Bool :=
  Solver.Machine.Image.check img && check D img keep reset c &&
    c.nodes.all (checkWrites D F img keep)

theorem sealedByte_found {img : Image} {keep : Nat → Bool} {a : Nat} {b : UInt8}
    (eq : sealedByte img keep a = some b) :
    ∃ g ∈ img.segments, g.covers a = true := by
  unfold sealedByte at eq
  split at eq
  · obtain ⟨g, found, _⟩ := Option.map_eq_some_iff.mp eq
    unfold find at found
    have cov := List.find?_some found
    exact ⟨g, List.mem_of_find?_eq_some found, cov⟩
  · contradiction

/-- A sealed address of a well-formed image does not wrap. -/
theorem sealedByte_bound {img : Image} {keep : Nat → Bool}
    (formed : Solver.Machine.Image.check img = true) {a : Nat} {b : UInt8}
    (eq : sealedByte img keep a = some b) : (UInt64.ofNat a).toNat = a := by
  obtain ⟨g, mem, cov⟩ := sealedByte_found eq
  have bounds := (Bool.and_eq_true_iff.mp formed).1
  have bound := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp bounds g mem)).2
  simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov bound
  have small : a < 2 ^ 64 := by omega
  simp [Nat.mod_eq_of_lt small]

theorem clear_sound {img : Image} {keep : Nat → Bool} {w : Nat × Nat}
    (ok : clear img keep w = true) {a : Nat} {b : UInt8}
    (eq : sealedByte img keep a = some b) (low : w.1 ≤ a) (high : a < w.1 + w.2) :
    False := by
  rcases Bool.or_eq_true_iff.mp ok with apart | bytes
  · obtain ⟨g, mem, cov⟩ := sealedByte_found eq
    have d := List.all_eq_true.mp apart g mem
    simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov
    simp only [Bool.or_eq_true, decide_eq_true_eq] at d
    omega
  · have free := List.all_eq_true.mp bytes (a - w.1) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_cancel' low, eq] at free
    cases free

/-- Steps inside the entry code are either retirements of the instruction in
    memory, or interference which keeps the program counter, every abstract
    state and every sealed byte. -/
def Guarded (M : MachineSemantics P) (init : MachineState P) (img : Image)
    (keep : Nat → Bool) (c : Cert D) : Prop :=
  ∀ s l t, Reachable M init s → InEntry D c s → M.step s l t →
    (I.pc t = I.pc s ∧ (∀ a, D.holds a s → D.holds a t) ∧
      ∀ a b, sealedByte img keep a = some b →
        t.memory (UInt64.ofNat a) = s.memory (UInt64.ofNat a)) ∨
    ∀ i len, I.decode (fetch s.memory (I.pc s) I.span) = some (i, len) →
      I.retire i (I.pc s) len s l t

/-- The premises of the unchecked composition are a special case. -/
theorem Guarded.of_protects {M : MachineSemantics P} {init : MachineState P}
    {img : Image} {keep : Nat → Bool} {c : Cert D}
    (protects : Protects M init img keep) (runs : Executes D M init c) :
    Guarded D M init img keep c := by
  intro s l t hr here step
  rcases runs s l t hr here step with ⟨pc, held⟩ | retire
  · exact Or.inl ⟨pc, held, protects s l t hr step⟩
  · exact Or.inr retire

theorem protected_split {M : MachineSemantics P} {init : MachineState P}
    {F : Footprint D} {img : Image} {keep : Nat → Bool} {reset : D.A} {c : Cert D}
    (ok : checkProtected D F img keep reset c = true)
    (loaded : Sealed img keep init.memory)
    (guarded : Guarded D M init img keep c)
    (start : I.pc init = img.entry) (state : D.holds reset init) :
    ∀ s, Reachable M init s → (InEntry D c s ∧ Sealed img keep s.memory) ∨
      ∃ h, Reachable M init h ∧ AtExit D img keep c h ∧ Reachable M h s := by
  simp only [checkProtected, Bool.and_eq_true] at ok
  obtain ⟨⟨formed, flow⟩, writes⟩ := ok
  have runs : Executes D M init c := fun s l t hr here step =>
    (guarded s l t hr here step).imp_left fun h => ⟨h.1, h.2.1⟩
  refine split_of_stable D flow loaded ?_ runs start state
  intro s l t hr here sealed_ step
  rcases guarded s l t hr here step with ⟨_, _, same⟩ | retire
  · intro a b eq
    rw [same a b eq]
    exact sealed_ a b eq
  obtain ⟨n, mem, pc, held⟩ := here
  have node := List.all_eq_true.mp writes n mem
  unfold checkWrites at node
  split at node
  · contradiction
  rename_i bytes win
  split at node
  · contradiction
  rename_i i len dec
  split at node
  · contradiction
  rename_i ws reported
  have fetched : fetch s.memory (I.pc s) I.span = bytes := by
    rw [pc]
    exact sealed_.fetch_eq win
  have edge := retire i len (by rw [fetched]; exact dec)
  rw [pc] at edge
  intro a b eq
  rw [← sealed_ a b eq]
  refine Classical.byContradiction fun changed => ?_
  obtain ⟨w, hw, low, high⟩ :=
    F.sound _ _ _ _ _ _ _ _ reported pc held edge (UInt64.ofNat a) changed
  rw [sealedByte_bound formed eq] at low high
  exact clear_sound (List.all_eq_true.mp node w hw) eq low high

/-- Safety of a linked ELF file with checked write protection of its entry code. -/
theorem elf_protected_safety {M : MachineSemantics P} {init : MachineState P}
    {F : Footprint D} {file : ByteArray} {physical : Bool} {img : Image}
    {before : PhysicalMemory} {keep : Nat → Bool} {reset : D.A} {c : Cert D}
    {Safe : MachineState P → Prop}
    (parsed : parse file physical = some img)
    (ok : checkProtected D F img keep reset c = true)
    (memory : init.memory = load img before)
    (guarded : Guarded D M init img keep c)
    (start : I.pc init = img.entry) (state : D.holds reset init)
    (early : ∀ s, InEntry D c s → Safe s)
    (body : ∀ h, Reachable M init h → AtExit D img keep c h →
      ∀ s, Reachable M h s → Safe s) :
    ∀ s, Reachable M init s → Safe s := by
  intro s hr
  have loaded : Sealed img keep init.memory :=
    memory ▸ (load_loaded (parse_check parsed) before).sealed keep
  rcases protected_split D ok loaded guarded start state s hr with
    h | ⟨h, reached, exit, rest⟩
  · exact early s h.1
  · exact body h reached exit s rest

end Solver.EndToEnd.Boot
