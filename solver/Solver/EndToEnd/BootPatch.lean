import Solver.EndToEnd.Boot

/-!
Entry code of a linked image whose text is rewritten while it runs.

A patch site is an address range together with the byte strings the range may
hold: the linked bytes, each replacement, and each intermediate encoding of a
multi-step rewrite. The checker decodes every certified instruction boundary
against every combination of site contents, so a rewrite may happen between any
two steps, including between two instructions of one site. The table is data
supplied by the caller; nothing here depends on how it was produced.

Instruction fetch is taken from current memory (`Executes`). Stale prefetch or
instruction-cache contents are not covered and belong to that premise.
-/
namespace Solver.EndToEnd.Boot
open Solver.Core Solver.Machine.Image

structure Site where
  base : Nat
  len : Nat
  variants : List (List UInt8)

def Site.covers (x : Site) (a : Nat) : Bool :=
  decide (x.base ≤ a) && decide (a < x.base + x.len)

/-- The image holds one of the listed variants at every site. -/
def linked (img : Image) (sites : List Site) : Bool :=
  sites.all fun x =>
    match window img (fun _ => true) x.base x.len with
    | none => false
    | some bytes => x.variants.contains bytes

/-- Sealed bytes outside all sites keep their image value, and every site holds
    one of its variants. -/
def Keeps (img : Image) (keep : Nat → Bool) (sites : List Site)
    (m m' : PhysicalMemory) : Prop :=
  (∀ a b, (∀ x ∈ sites, x.covers a = false) → sealedByte img keep a = some b →
    m' (UInt64.ofNat a) = m (UInt64.ofNat a)) ∧
  ∀ x ∈ sites, fetch m' x.base x.len = fetch m x.base x.len ∨
    fetch m' x.base x.len ∈ x.variants

/-- The text a state may hold after any history of rewrites. -/
def Variant (img : Image) (keep : Nat → Bool) (sites : List Site)
    (m : PhysicalMemory) : Prop :=
  (∀ a b, (∀ x ∈ sites, x.covers a = false) → sealedByte img keep a = some b →
    m (UInt64.ofNat a) = b) ∧
  ∀ x ∈ sites, fetch m x.base x.len ∈ x.variants

/-- The rewrite premise: every step respects the site table. -/
def Patching {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (img : Image) (keep : Nat → Bool) (sites : List Site) : Prop :=
  ∀ s l t, Reachable M init s → M.step s l t → Keeps img keep sites s.memory t.memory

theorem Variant.keeps {img : Image} {keep : Nat → Bool} {sites : List Site}
    {m m' : PhysicalMemory} (h : Variant img keep sites m)
    (step : Keeps img keep sites m m') : Variant img keep sites m' := by
  refine ⟨fun a b out eq => ?_, fun x mem => ?_⟩
  · rw [step.1 a b out eq]
    exact h.1 a b out eq
  · rcases step.2 x mem with same | new
    · rw [same]
      exact h.2 x mem
    · exact new

theorem Loaded.variant {img : Image} {sites : List Site} {m : PhysicalMemory}
    (h : Loaded img m) (keep : Nat → Bool) (ok : linked img sites = true) :
    Variant img keep sites m := by
  refine ⟨fun a b _ eq => h.sealed keep a b eq, fun x mem => ?_⟩
  have one := List.all_eq_true.mp ok x mem
  split at one
  · contradiction
  rename_i bytes win
  rw [(h.sealed fun _ => true).fetch_eq win]
  exact List.contains_iff_mem.mp one

theorem Patching.reachable {P : Platform} {M : MachineSemantics P}
    {init : MachineState P} {img : Image} {keep : Nat → Bool} {sites : List Site}
    (h : Patching M init img keep sites) (start : Variant img keep sites init.memory) :
    ∀ s, Reachable M init s → Variant img keep sites s.memory := by
  have both : ∀ s, Reachable M init s →
      Reachable M init s ∧ Variant img keep sites s.memory := by
    apply Reachable.invariant_induction
    · exact ⟨.refl _, start⟩
    · rintro s l t ⟨hr, inv⟩ step
      exact ⟨hr.step step, inv.keeps (h s l t hr step)⟩
  exact fun s hr => (both s hr).2

/-! ### Discharging the rewrite premise for whole-site writes -/

/-- Memory after `bytes` has been written at `base` in one step. -/
def poke (m : PhysicalMemory) (base : Nat) (bytes : List UInt8) : PhysicalMemory :=
  fun p => if base ≤ p.toNat then
    match bytes[p.toNat - base]? with
    | some b => b
    | none => m p
  else m p

def apart (x y : Site) : Prop :=
  x.base + x.len ≤ y.base ∨ y.base + y.len ≤ x.base

private theorem fetch_congr {m m' : PhysicalMemory} {a n : Nat}
    (h : ∀ i, i < n → m' (UInt64.ofNat (a + i)) = m (UInt64.ofNat (a + i))) :
    fetch m' a n = fetch m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first := h 0 (Nat.succ_pos n)
    rw [Nat.add_zero] at first
    simp only [fetch, first]
    rw [ih fun i lt => by
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact h (i + 1) (Nat.succ_lt_succ lt)]

private theorem fetch_of_bytes {m : PhysicalMemory} {a : Nat} {bytes : List UInt8}
    (h : ∀ i (lt : i < bytes.length), m (UInt64.ofNat (a + i)) = bytes[i]) :
    fetch m a bytes.length = bytes := by
  induction bytes generalizing a with
  | nil => rfl
  | cons b rest ih =>
    have first := h 0 (Nat.succ_pos _)
    rw [Nat.add_zero] at first
    simp only [List.length_cons, fetch, first, List.getElem_cons_zero]
    rw [ih fun i lt => by
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact h (i + 1) (Nat.succ_lt_succ lt)]

private theorem toNat_small {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by
  simp [Nat.mod_eq_of_lt h]

private theorem sealed_small {img : Image} (ok : Solver.Machine.Image.check img = true)
    {keep : Nat → Bool} {a : Nat} {b : UInt8} (eq : sealedByte img keep a = some b) :
    a < 2 ^ 64 := by
  unfold sealedByte at eq
  split at eq
  · obtain ⟨g, found, _⟩ := Option.map_eq_some_iff.mp eq
    unfold find at found
    have cov := List.find?_some found
    have bound := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp ok).1 g (List.mem_of_find?_eq_some found))).2
    simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov bound
    omega
  · contradiction

/-- Writing one listed variant over its whole site respects the table, provided
    sites do not overlap. Torn writes need their intermediate bytes as variants
    of smaller sites or as separate steps through this rule. -/
theorem Keeps.poke {img : Image} (ok : Solver.Machine.Image.check img = true)
    {keep : Nat → Bool} {sites : List Site} (m : PhysicalMemory) {x : Site}
    (mem : x ∈ sites) (disjoint : ∀ y ∈ sites, y = x ∨ apart x y)
    (bound : ∀ y ∈ sites, y.base + y.len ≤ 2 ^ 64)
    {v : List UInt8} (listed : v ∈ x.variants) (size : v.length = x.len) :
    Keeps img keep sites m (poke m x.base v) := by
  have outside : ∀ a, a < 2 ^ 64 → x.covers a = false →
      Boot.poke m x.base v (UInt64.ofNat a) = m (UInt64.ofNat a) := by
    intro a small out
    simp only [Site.covers, Bool.and_eq_false_iff, decide_eq_false_iff_not] at out
    unfold Boot.poke
    rw [toNat_small small]
    split
    · rw [List.getElem?_eq_none (by omega)]
    · rfl
  refine ⟨fun a b out eq => outside a (sealed_small ok eq) (out x mem), fun y ymem => ?_⟩
  rcases disjoint y ymem with rfl | far
  · refine Or.inr ?_
    have whole : fetch (Boot.poke m y.base v) y.base v.length = v := by
      refine fetch_of_bytes fun i lt => ?_
      have := bound y ymem
      unfold Boot.poke
      rw [toNat_small (by omega), ite_eq_left (Nat.le_add_right ..), Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem lt]
    rw [size] at whole
    rwa [whole]
  · refine Or.inl (fetch_congr fun i lt => ?_)
    have := bound y ymem
    refine outside _ (by omega) ?_
    unfold apart at far
    simp only [Site.covers, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

theorem Keeps.refl (img : Image) (keep : Nat → Bool) (sites : List Site)
    (m : PhysicalMemory) : Keeps img keep sites m m :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => Or.inl rfl⟩

/-! ### All instruction windows the table allows -/

/-- Every byte string of length `n` which may be fetched at `a`. `pending` is the
    rest of the variant chosen for the site being read. `none` rejects a window
    containing an unsealed byte or a variant too short for its site. -/
def choices (img : Image) (keep : Nat → Bool) (sites : List Site) :
    Nat → Nat → List UInt8 → Option (List (List UInt8))
  | _, 0, _ => some [[]]
  | a, n + 1, b :: pending =>
    (choices img keep sites (a + 1) n pending).map (·.map (b :: ·))
  | a, n + 1, [] =>
    match sites.find? (·.covers a) with
    | none => do
      let b ← sealedByte img keep a
      let rest ← choices img keep sites (a + 1) n []
      return rest.map (b :: ·)
    | some x => do
      let each ← x.variants.mapM fun v =>
        match v.drop (a - x.base) with
        | [] => none
        | b :: pending =>
          (choices img keep sites (a + 1) n pending).map (·.map (b :: ·))
      return each.flatten

private theorem mapM_mem {α β : Type} {f : α → Option β} {l : List α} {out : List β}
    (h : l.mapM f = some out) {x : α} (mem : x ∈ l) : ∃ y ∈ out, f x = some y := by
  induction l generalizing out with
  | nil => cases mem
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, ys, hys, eq⟩ := h
    cases eq
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨y, List.mem_cons_self .., hy⟩
    · obtain ⟨z, hz, fz⟩ := ih hys later
      exact ⟨z, List.mem_cons_of_mem _ hz, fz⟩

private theorem fetch_drop (m : PhysicalMemory) (a n k : Nat) :
    (fetch m a n).drop k = fetch m (a + k) (n - k) := by
  induction k generalizing a n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp [fetch]
    | succ n =>
      rw [fetch, List.drop_succ_cons, ih, Nat.succ_sub_succ, Nat.add_assoc, Nat.add_comm 1]

private theorem fetch_length (m : PhysicalMemory) (a n : Nat) :
    (fetch m a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [fetch, ih]

theorem Variant.fetch_mem {img : Image} {keep : Nat → Bool} {sites : List Site}
    {m : PhysicalMemory} (h : Variant img keep sites m) {a n : Nat}
    {pending : List UInt8} {all : List (List UInt8)}
    (w : choices img keep sites a n pending = some all)
    (ahead : fetch m a pending.length = pending) : fetch m a n ∈ all := by
  induction n generalizing a pending all with
  | zero =>
    simp only [choices, Option.some.injEq] at w
    subst w
    exact List.mem_singleton_self _
  | succ n ih =>
    cases pending with
    | cons b pending =>
      simp only [choices, Option.map_eq_some_iff] at w
      obtain ⟨rest, hr, rfl⟩ := w
      simp only [List.length_cons, fetch, List.cons.injEq] at ahead
      rw [fetch, ahead.1]
      exact List.mem_map_of_mem (ih hr ahead.2)
    | nil =>
      simp only [choices] at w
      split at w
      · rename_i free
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at w
        obtain ⟨b, hb, rest, hr, eq⟩ := w
        cases eq
        have out : ∀ x ∈ sites, x.covers a = false := fun x mem =>
          Bool.eq_false_iff.mpr (List.find?_eq_none.mp free x mem)
        rw [fetch, h.1 a b out hb]
        exact List.mem_map_of_mem (ih hr rfl)
      · rename_i x found
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at w
        obtain ⟨each, he, eq⟩ := w
        cases eq
        have cov := List.find?_some found
        have listed := h.2 x (List.mem_of_find?_eq_some found)
        obtain ⟨y, ymem, fy⟩ := mapM_mem he listed
        simp only [Site.covers, Bool.and_eq_true, decide_eq_true_eq] at cov
        rw [fetch_drop, Nat.add_sub_cancel' cov.1] at fy
        refine List.mem_flatten.mpr ⟨y, ymem, ?_⟩
        split at fy
        · contradiction
        rename_i b rest dropped
        simp only [Option.map_eq_some_iff] at fy
        obtain ⟨tails, ht, rfl⟩ := fy
        have len := congrArg List.length dropped
        rw [fetch_length, List.length_cons] at len
        rw [len, fetch, List.cons.injEq] at dropped
        rw [fetch, dropped.1]
        exact List.mem_map_of_mem (ih ht (by
          have tail := dropped.2
          rw [← tail, fetch_length]))

/-! ### Entry certificates over patched text -/

variable {P : Platform} {I : Isa P} (D : Domain I)

/-- Every window the table allows at the node decodes, with covered successors. -/
def checkPatchedNode (img : Image) (keep : Nat → Bool) (sites : List Site)
    (c : Cert D) (n : Nat × D.A) : Bool :=
  match choices img keep sites n.1 I.span [] with
  | none => false
  | some all => all.all fun bytes =>
    match I.decode bytes with
    | none => false
    | some (i, len) =>
      match D.next i n.1 len n.2 with
      | none => false
      | some out => out.all (covered D c)

def checkPatched (img : Image) (keep : Nat → Bool) (sites : List Site)
    (reset : D.A) (c : Cert D) : Bool :=
  linked img sites && covered D ⟨c.nodes, []⟩ (img.entry, reset) &&
    c.nodes.all (checkPatchedNode D img keep sites c)

def AtPatchedExit (img : Image) (keep : Nat → Bool) (sites : List Site)
    (c : Cert D) (s : MachineState P) : Prop :=
  Variant img keep sites s.memory ∧ ∃ n ∈ c.exits, I.pc s = n.1 ∧ D.holds n.2 s

theorem patched_split {M : MachineSemantics P} {init : MachineState P}
    {img : Image} {keep : Nat → Bool} {sites : List Site} {reset : D.A} {c : Cert D}
    (ok : checkPatched D img keep sites reset c = true)
    (loaded : Loaded img init.memory)
    (patching : Patching M init img keep sites)
    (runs : Executes D M init c)
    (start : I.pc init = img.entry) (state : D.holds reset init) :
    ∀ s, Reachable M init s → InEntry D c s ∨
      ∃ h, Reachable M init h ∧ AtPatchedExit D img keep sites c h ∧ Reachable M h s := by
  simp only [checkPatched, Bool.and_eq_true] at ok
  obtain ⟨⟨link, first⟩, nodes⟩ := ok
  have initial : InEntry D c init := by
    rcases covered_sound D (c := ⟨c.nodes, []⟩) first start state with ⟨_, mem, _⟩ | h
    · cases mem
    · exact h
  have code := patching.reachable (Loaded.variant loaded keep link)
  have both : ∀ s, Reachable M init s → Reachable M init s ∧ (InEntry D c s ∨
      ∃ h, Reachable M init h ∧ AtPatchedExit D img keep sites c h ∧
        Reachable M h s) := by
    apply Reachable.invariant_induction
    · exact ⟨.refl _, Or.inl initial⟩
    rintro s l t ⟨hr, inv⟩ step
    have ht := hr.step step
    refine ⟨ht, ?_⟩
    rcases inv with here | ⟨h, reached, exit, rest⟩
    case inr =>
      exact Or.inr ⟨h, reached, exit, rest.step step⟩
    rcases runs s l t hr here step with ⟨same, held⟩ | retire
    · obtain ⟨n, mem, pc, now⟩ := here
      exact Or.inl ⟨n, mem, same.trans pc, held _ now⟩
    obtain ⟨n, mem, pc, held⟩ := here
    have node := List.all_eq_true.mp nodes n mem
    unfold checkPatchedNode at node
    split at node
    · contradiction
    rename_i all win
    have fetched : fetch s.memory (I.pc s) I.span ∈ all := by
      rw [pc]
      exact (code s hr).fetch_mem win rfl
    have one := List.all_eq_true.mp node _ fetched
    split at one
    · contradiction
    rename_i i len dec
    split at one
    · contradiction
    rename_i out next
    have edge := retire i len dec
    rw [pc] at edge
    obtain ⟨p, hp, tpc, theld⟩ := D.next_sound _ _ _ _ _ _ _ _ next pc held edge
    rcases covered_sound D (List.all_eq_true.mp one p hp) tpc theld with exit | again
    · exact Or.inr ⟨t, ht, ⟨code t ht, exit⟩, .refl _⟩
    · exact Or.inl again
  exact fun s hr => (both s hr).2

/-- Compose patched entry code, parsed from the ELF file, with a safety theorem
    of the following layer. That layer starts from text which respects the table,
    and the table keeps holding for the rest of the execution. -/
theorem elf_patched_safety {M : MachineSemantics P} {init : MachineState P}
    {file : ByteArray} {physical : Bool} {img : Image} {before : PhysicalMemory}
    {keep : Nat → Bool} {sites : List Site} {reset : D.A} {c : Cert D}
    {Safe : MachineState P → Prop}
    (parsed : parse file physical = some img)
    (ok : checkPatched D img keep sites reset c = true)
    (memory : init.memory = load img before)
    (patching : Patching M init img keep sites)
    (runs : Executes D M init c)
    (start : I.pc init = img.entry) (state : D.holds reset init)
    (early : ∀ s, InEntry D c s → Variant img keep sites s.memory → Safe s)
    (body : ∀ h, Reachable M init h → AtPatchedExit D img keep sites c h →
      ∀ s, Reachable M h s → Variant img keep sites s.memory → Safe s) :
    ∀ s, Reachable M init s → Safe s := by
  intro s hr
  have loaded : Loaded img init.memory :=
    memory ▸ load_loaded (parse_check parsed) before
  have link : linked img sites = true := by
    simp only [checkPatched, Bool.and_eq_true] at ok
    exact ok.1.1
  have code := patching.reachable (Loaded.variant loaded keep link) s hr
  rcases patched_split D ok loaded patching runs start state s hr with
    h | ⟨h, reached, exit, rest⟩
  · exact early s h code
  · exact body h reached exit s rest code

end Solver.EndToEnd.Boot
