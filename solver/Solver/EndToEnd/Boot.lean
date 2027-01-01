import Solver.Machine.Image

/-!
Entry code of a linked image. A certificate lists, for each instruction address,
an abstract state. The checker decodes every instruction from the sealed bytes
of the image, so the program is never supplied separately from the binary. Loops
are allowed. Control leaves the certificate only through declared exits, where
any theorem about the following layer applies.

The instruction decoder and abstract transfer are parameters. Their soundness is
proved once per instruction set. Termination of the entry code is not claimed.
-/
namespace Solver.EndToEnd.Boot
open Solver.Core Solver.Machine.Image

/-- An instruction set as seen by the entry-code checker. -/
structure Isa (P : Platform) where
  Insn : Type
  /-- Largest instruction encoding in bytes. -/
  span : Nat
  /-- Decode the instruction at the head of the bytes, returning its length. -/
  decode : List UInt8 → Option (Insn × Nat)
  pc : MachineState P → Nat
  /-- One retirement of the decoded instruction on the booting processor. -/
  retire : Insn → Nat → Nat → MachineState P → Label → MachineState P → Prop

/-- A sound abstract transfer function for an instruction set. -/
structure Domain {P : Platform} (I : Isa P) where
  A : Type
  holds : A → MachineState P → Prop
  le : A → A → Bool
  le_sound : ∀ a b s, le a b = true → holds a s → holds b s
  /-- Successor addresses and states; `none` rejects the instruction. -/
  next : I.Insn → Nat → Nat → A → Option (List (Nat × A))
  next_sound : ∀ i pc len a out s l t, next i pc len a = some out →
    I.pc s = pc → holds a s → I.retire i pc len s l t →
    ∃ p ∈ out, I.pc t = p.1 ∧ holds p.2 t

variable {P : Platform} {I : Isa P} (D : Domain I)

structure Cert where
  nodes : List (Nat × D.A)
  exits : List (Nat × D.A)

/-- The successor is covered by an exit or by a node at the same address. -/
def covered (c : Cert D) (p : Nat × D.A) : Bool :=
  (c.exits ++ c.nodes).any fun q => q.1 == p.1 && D.le p.2 q.2

def checkNode (img : Image) (keep : Nat → Bool) (c : Cert D) (n : Nat × D.A) : Bool :=
  match window img keep n.1 I.span with
  | none => false
  | some bytes =>
    match I.decode bytes with
    | none => false
    | some (i, len) =>
      match D.next i n.1 len n.2 with
      | none => false
      | some out => out.all (covered D c)

/-- The image entry is a node with the reset state, and every node is closed. -/
def check (img : Image) (keep : Nat → Bool) (reset : D.A) (c : Cert D) : Bool :=
  covered D ⟨c.nodes, []⟩ (img.entry, reset) &&
    c.nodes.all (checkNode D img keep c)

/-- The state is at a certified instruction boundary of the entry code. -/
def InEntry (c : Cert D) (s : MachineState P) : Prop :=
  ∃ n ∈ c.nodes, I.pc s = n.1 ∧ D.holds n.2 s

/-- The state satisfies the contract of one of the declared exits. -/
def AtExit (img : Image) (keep : Nat → Bool) (c : Cert D) (s : MachineState P) : Prop :=
  Sealed img keep s.memory ∧ ∃ n ∈ c.exits, I.pc s = n.1 ∧ D.holds n.2 s

/-- Every step taken inside the entry code either retires the instruction found
    in memory at the program counter, or is interference which keeps the program
    counter and every abstract state of the booting processor. -/
def Executes (M : MachineSemantics P) (init : MachineState P) (c : Cert D) : Prop :=
  ∀ s l t, Reachable M init s → InEntry D c s → M.step s l t →
    (I.pc t = I.pc s ∧ ∀ a, D.holds a s → D.holds a t) ∨
    ∀ i len, I.decode (fetch s.memory (I.pc s) I.span) = some (i, len) →
      I.retire i (I.pc s) len s l t

private theorem covered_sound {c : Cert D} {p : Nat × D.A} (h : covered D c p = true)
    {s : MachineState P} (at_ : I.pc s = p.1) (holds : D.holds p.2 s) :
    (∃ n ∈ c.exits, I.pc s = n.1 ∧ D.holds n.2 s) ∨ InEntry D c s := by
  obtain ⟨q, mem, ok⟩ := List.any_eq_true.mp h
  obtain ⟨same, le⟩ := Bool.and_eq_true_iff.mp ok
  have pc : I.pc s = q.1 := at_.trans (beq_iff_eq.mp same).symm
  have held := D.le_sound _ _ _ le holds
  rcases List.mem_append.mp mem with e | n
  · exact Or.inl ⟨q, e, pc, held⟩
  · exact Or.inr ⟨q, n, pc, held⟩

/-- Every reachable state is still in the entry code, or lies on an execution
    that passed through a declared exit with its contract established. -/
theorem reach_split {M : MachineSemantics P} {init : MachineState P}
    {img : Image} {keep : Nat → Bool} {reset : D.A} {c : Cert D}
    (ok : check D img keep reset c = true)
    (loaded : Sealed img keep init.memory)
    (protects : Protects M init img keep)
    (runs : Executes D M init c)
    (start : I.pc init = img.entry) (state : D.holds reset init) :
    ∀ s, Reachable M init s → InEntry D c s ∨
      ∃ h, Reachable M init h ∧ AtExit D img keep c h ∧ Reachable M h s := by
  obtain ⟨first, nodes⟩ := Bool.and_eq_true_iff.mp ok
  have initial : InEntry D c init := by
    rcases covered_sound D (c := ⟨c.nodes, []⟩) first start state with ⟨_, mem, _⟩ | h
    · cases mem
    · exact h
  have code := protects.reachable loaded
  have both : ∀ s, Reachable M init s → Reachable M init s ∧ (InEntry D c s ∨
      ∃ h, Reachable M init h ∧ AtExit D img keep c h ∧ Reachable M h s) := by
    apply Reachable.invariant_induction
    · exact ⟨.refl _, Or.inl initial⟩
    rintro s l t ⟨hr, inv⟩ step
    have ht := hr.step step
    refine ⟨ht, ?_⟩
    rcases inv with here | ⟨h, reached, exit, rest⟩
    case inr =>
      exact Or.inr ⟨h, reached, exit, rest.step step⟩
    rcases runs s l t hr here step with ⟨same, keep⟩ | retire
    · obtain ⟨n, mem, pc, held⟩ := here
      exact Or.inl ⟨n, mem, same.trans pc, keep _ held⟩
    obtain ⟨n, mem, pc, held⟩ := here
    have node := List.all_eq_true.mp nodes n mem
    unfold checkNode at node
    split at node
    · contradiction
    rename_i bytes win
    split at node
    · contradiction
    rename_i i len dec
    split at node
    · contradiction
    rename_i out next
    have fetched : fetch s.memory (I.pc s) I.span = bytes := by
      rw [pc]
      exact (code s hr).fetch_eq win
    have edge := retire i len (by rw [fetched]; exact dec)
    rw [pc] at edge
    obtain ⟨p, hp, tpc, theld⟩ := D.next_sound _ _ _ _ _ _ _ _ next pc held edge
    rcases covered_sound D (List.all_eq_true.mp node p hp) tpc theld with exit | again
    · exact Or.inr ⟨t, ht, ⟨code t ht, exit⟩, .refl _⟩
    · exact Or.inl again
  exact fun s hr => (both s hr).2

/-- Compose the binary entry code with a safety theorem of the following layer.
    `body` may come from any view or contract proved over the same machine. -/
theorem boot_safety {M : MachineSemantics P} {init : MachineState P}
    {img : Image} {keep : Nat → Bool} {reset : D.A} {c : Cert D}
    {Safe : MachineState P → Prop}
    (ok : check D img keep reset c = true)
    (loaded : Sealed img keep init.memory)
    (protects : Protects M init img keep)
    (runs : Executes D M init c)
    (start : I.pc init = img.entry) (state : D.holds reset init)
    (early : ∀ s, InEntry D c s → Safe s)
    (body : ∀ h, Reachable M init h → AtExit D img keep c h →
      ∀ s, Reachable M h s → Safe s) :
    ∀ s, Reachable M init s → Safe s := by
  intro s hr
  rcases reach_split D ok loaded protects runs start state s hr with h | ⟨h, reached, exit, rest⟩
  · exact early s h
  · exact body h reached exit s rest

/-- The same composition from the ELF file: the checked image is the one parsed
    from the linked bytes, and the loader copies exactly that image. -/
theorem elf_boot_safety {M : MachineSemantics P} {init : MachineState P}
    {file : ByteArray} {physical : Bool} {img : Image} {before : PhysicalMemory}
    {keep : Nat → Bool} {reset : D.A} {c : Cert D} {Safe : MachineState P → Prop}
    (parsed : parse file physical = some img)
    (ok : check D img keep reset c = true)
    (memory : init.memory = load img before)
    (protects : Protects M init img keep)
    (runs : Executes D M init c)
    (start : I.pc init = img.entry) (state : D.holds reset init)
    (early : ∀ s, InEntry D c s → Safe s)
    (body : ∀ h, Reachable M init h → AtExit D img keep c h →
      ∀ s, Reachable M h s → Safe s) :
    ∀ s, Reachable M init s → Safe s :=
  boot_safety D ok (memory ▸ (load_loaded (parse_check parsed) before).sealed keep)
    protects runs start state early body

end Solver.EndToEnd.Boot
