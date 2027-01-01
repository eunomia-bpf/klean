import Solver.Llvm.Symbolic.Ram

/-!
Separation of physical scalar accesses. A footprint is the byte interval of
one translated access, so virtual aliases and CPU identity play no role.

Stores to separated footprints frame loads and commute, for any number of
stores and symbolic addresses. A load after a store observes the masked word
and its definedness. Footprints inside an isolated region keep their response
across every raw hardware interleaving.

Alignment, language provenance and the binding from a source pointer to a
physical address are not established here.
-/
namespace Klean.Llvm.Symbolic.Separation
open Solver.Core Solver.Machine Effect Effect.Hardware

/-- The byte intervals do not meet. Neither side is assumed to be aligned. -/
def Separated (p : PhysAddr) (w : Nat) (q : PhysAddr) (n : Nat) : Prop :=
  p.toNat + w ≤ q.toNat ∨ q.toNat + n ≤ p.toNat

theorem Separated.symm {p q : PhysAddr} {w n : Nat} (h : Separated p w q n) :
    Separated q n p w := Or.symm h

private theorem byte_toNat (q : PhysAddr) (n i : Nat) (extent : q.toNat + n ≤ 2^64)
    (hi : i < n) : (q.toNat + i).toUInt64.toNat = q.toNat + i := by
  have bound : q.toNat + i < 2^64 := by omega
  simp [Nat.toUInt64, Nat.mod_eq_of_lt bound]

theorem writeLE_outside (mem : PhysicalMemory) (p : PhysAddr) (w : Nat) (x : UInt64)
    (a : PhysAddr) (away : a.toNat < p.toNat ∨ p.toNat + w ≤ a.toNat) :
    DMA.writeLE mem p w x a = mem a := by
  unfold DMA.writeLE
  dsimp only
  rw [ite_eq_right (by omega)]

theorem mark_outside (marks : Region) (p : PhysAddr) (w : Nat) (value : Bool)
    (a : PhysAddr) (away : a.toNat < p.toNat ∨ p.toNat + w ≤ a.toNat) :
    DMA.mark marks p w value a = marks a := by
  unfold DMA.mark
  rw [ite_eq_right (by omega)]

theorem readLE_congr {m m' : PhysicalMemory} {q : PhysAddr} {n : Nat}
    (same : ∀ i, i < n → m (q.toNat + i).toUInt64 = m' (q.toNat + i).toUInt64) :
    DMA.readLE m q n = DMA.readLE m' q n := by
  unfold DMA.readLE
  have fold : ∀ (l : List Nat) (acc : Nat), (∀ i ∈ l, i < n) →
      l.foldl (fun acc i => acc + (m (q.toNat + i).toUInt64).toNat * 2^(8*i)) acc =
        l.foldl (fun acc i => acc + (m' (q.toNat + i).toUInt64).toNat * 2^(8*i)) acc := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons i rest ih =>
      intro acc bound
      rw [List.foldl_cons, List.foldl_cons, same i (bound i List.mem_cons_self)]
      exact ih _ fun j hj => bound j (List.mem_cons_of_mem _ hj)
  rw [fold _ _ fun i hi => List.mem_range.mp hi]

theorem hasPoison_congr {m m' : Region} {q : PhysAddr} {n : Nat}
    (same : ∀ i, i < n → m (q.toNat + i).toUInt64 = m' (q.toNat + i).toUInt64) :
    DMA.hasPoison m q n = DMA.hasPoison m' q n := by
  rw [Bool.eq_iff_iff]
  simp only [DMA.hasPoison, List.any_eq_true, List.mem_range]
  exact exists_congr fun i => and_congr_right fun hi => by rw [same i hi]

variable {p : Platform} {d : DeviceSpec}

/-- A language load depends only on the bytes and marks in its footprint. -/
theorem readResponse_congr {s t : System p d} {q : PhysAddr} {n : Nat}
    (bytes : ∀ i, i < n →
      t.memory (q.toNat + i).toUInt64 = s.memory (q.toNat + i).toUInt64)
    (marks : ∀ i, i < n →
      t.memorySys.poison (q.toNat + i).toUInt64 = s.memorySys.poison (q.toNat + i).toUInt64) :
    readResponse (p := p) (d := d) t q n = readResponse (p := p) (d := d) s q n := by
  unfold readResponse
  rw [readLE_congr bytes, hasPoison_congr marks]

/-- One scalar store. The value and definedness may depend on symbolic input. -/
structure Write where
  addr : PhysAddr
  width : Nat
  value : UInt64
  poison : Bool := false

def Write.apply (s : System p d) (a : Write) : System p d :=
  DMA.store (base := platform p) (d := d) s a.addr a.width a.value a.poison

/-- Program order: the head of the list is issued first. -/
def storeAll (s : System p d) (ws : List Write) : System p d := ws.foldl Write.apply s

/-- What a later load of the same footprint observes. -/
def Write.response (a : Write) : EffectResponse :=
  if a.poison then .poison else .word (a.value.toNat % 2^(8 * a.width)).toUInt64

/-- A store frames every load of a separated footprint. -/
theorem readResponse_write (s : System p d) (a : Write) (q : PhysAddr) (n : Nat)
    (sep : Separated a.addr a.width q n) (extent : q.toNat + n ≤ 2^64) :
    readResponse (p := p) (d := d) (a.apply s) q n = readResponse (p := p) (d := d) s q n := by
  have away : ∀ i, i < n → (q.toNat + i).toUInt64.toNat < a.addr.toNat ∨
      a.addr.toNat + a.width ≤ (q.toNat + i).toUInt64.toNat := by
    intro i hi
    rw [byte_toNat q n i extent hi]
    unfold Separated at sep
    omega
  exact readResponse_congr
    (fun i hi => writeLE_outside _ _ _ _ _ (away i hi))
    (fun i hi => mark_outside _ _ _ _ _ (away i hi))

/-- A nonempty scalar load returns the stored word truncated to the access
width, or poison when the stored value was poison. -/
theorem readResponse_write_self (s : System p d) (a : Write) (positive : 0 < a.width)
    (extent : a.addr.toNat + a.width ≤ 2^64) :
    readResponse (p := p) (d := d) (a.apply s) a.addr a.width = a.response := by
  have marked : DMA.hasPoison (a.apply s).memorySys.poison a.addr a.width = a.poison :=
    DMA.hasPoison_mark _ _ _ _ positive extent
  have word : DMA.readLE (a.apply s).memory a.addr a.width =
      (a.value.toNat % 2^(8 * a.width)).toUInt64 := by
    unfold DMA.readLE
    rw [Ram.decodeBytes _ a.addr a.width a.value.toNat]
    intro i hi
    have here := byte_toNat a.addr a.width i extent hi
    have le : a.addr.toNat ≤ a.addr.toNat + i := Nat.le_add_right _ _
    simp only [Write.apply, DMA.store, DMA.writeLE, here, Nat.add_sub_cancel_left, le, hi,
      and_self, ↓reduceIte]
    simp [Nat.toUInt8]
  unfold readResponse Write.response
  rw [marked, word]

/-- Any number of separated stores leaves a load unchanged. -/
theorem readResponse_storeAll (s : System p d) (ws : List Write) (q : PhysAddr) (n : Nat)
    (sep : ∀ a ∈ ws, Separated a.addr a.width q n) (extent : q.toNat + n ≤ 2^64) :
    readResponse (p := p) (d := d) (storeAll s ws) q n =
      readResponse (p := p) (d := d) s q n := by
  induction ws generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [storeAll, List.foldl_cons]
    exact (ih (a.apply s) (fun b hb => sep b (List.mem_cons_of_mem _ hb))).trans
      (readResponse_write s a q n (sep a List.mem_cons_self) extent)

/-- The last store to a footprint wins. Earlier stores are unrestricted and
may overlap it. Later stores must be separated from it. -/
theorem readResponse_storeAll_last (s : System p d) (before after : List Write) (a : Write)
    (positive : 0 < a.width) (extent : a.addr.toNat + a.width ≤ 2^64)
    (sep : ∀ b ∈ after, Separated b.addr b.width a.addr a.width) :
    readResponse (p := p) (d := d) (storeAll s (before ++ a :: after)) a.addr a.width =
      a.response := by
  rw [storeAll, List.foldl_append, List.foldl_cons]
  exact (readResponse_storeAll _ after _ _ sep extent).trans
    (readResponse_write_self _ a positive extent)

/-- Separated stores commute on the whole machine state, including both the
physical bytes and their definedness marks. -/
theorem store_comm (s : System p d) (a b : Write)
    (sep : Separated a.addr a.width b.addr b.width) :
    b.apply (a.apply s) = a.apply (b.apply s) := by
  have bytes : DMA.writeLE (DMA.writeLE s.memory a.addr a.width a.value)
        b.addr b.width b.value =
      DMA.writeLE (DMA.writeLE s.memory b.addr b.width b.value) a.addr a.width a.value := by
    funext x
    unfold DMA.writeLE
    dsimp only
    unfold Separated at sep
    split <;> split <;> first | rfl | omega
  have marks : DMA.mark (DMA.mark s.memorySys.poison a.addr a.width a.poison)
        b.addr b.width b.poison =
      DMA.mark (DMA.mark s.memorySys.poison b.addr b.width b.poison)
        a.addr a.width a.poison := by
    funext x
    unfold DMA.mark
    unfold Separated at sep
    split <;> split <;> first | rfl | omega
  simp only [Write.apply, DMA.store, bytes, marks]

/-- The address of element `i` of an array with the given byte stride. -/
def element (base : PhysAddr) (stride i : Nat) : PhysAddr := (base.toNat + i * stride).toUInt64

theorem element_toNat {base : PhysAddr} {stride i count : Nat}
    (extent : base.toNat + count * stride < 2^64) (hi : i < count) :
    (element base stride i).toNat = base.toNat + i * stride := by
  have le : i * stride ≤ count * stride := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
  have bound : base.toNat + i * stride < 2^64 := by omega
  simp [element, Nat.toUInt64, Nat.mod_eq_of_lt bound]

/-- Distinct in-bounds elements are separated when an access fits the stride. -/
theorem element_separated {base : PhysAddr} {stride width i j count : Nat}
    (fit : width ≤ stride) (extent : base.toNat + count * stride < 2^64)
    (hi : i < count) (hj : j < count) (ne : i ≠ j) :
    Separated (element base stride i) width (element base stride j) width := by
  unfold Separated
  rw [element_toNat extent hi, element_toNat extent hj]
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    omega

/-- The load rule of the translated machine observes the response above for
any CPU. Device reads carry a different label and are not covered. -/
theorem load_response {b : Binding} {s t : System p d} {c req res l q n x}
    (h : Handle p d b s c req res l t) (read : l = .vis (.memRead c .normal q n x .none)) :
    res = readResponse (p := p) (d := d) s q n ∧ t = s := by
  cases h with
  | read => cases read; exact ⟨rfl, rfl⟩
  | io =>
    unfold Bus.Access.event at read
    split at read <;> cases read
  | _ => cases read

/-- Interference stability. Other CPUs, DMA completions and devices cannot
change the response of a footprint inside a region isolated at the start of
the trace. Isolation is a premise about the initial state. -/
theorem readResponse_stable {b : Binding} {s t : System p d} {r : Region} {tr : Trace}
    (safe : DMA.Isolated (base := platform p) (d := d) s r)
    (run : Steps (Hardware.machine p d b) s tr t) (q : PhysAddr) (n : Nat)
    (inside : ∀ i, i < n → r (q.toNat + i).toUInt64 = true) :
    readResponse (p := p) (d := d) t q n = readResponse (p := p) (d := d) s q n :=
  readResponse_congr
    (fun i hi => (isolated_trace safe run).2.2 _ (inside i hi))
    (fun i hi => isolated_marks_trace safe run _ (inside i hi))

end Klean.Llvm.Symbolic.Separation
