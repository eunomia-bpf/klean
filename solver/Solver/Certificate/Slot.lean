import Solver.Certificate.Publication
import Solver.Certificate.Precedence

/-! Power-of-two submission rings. The selected slot uses the first producer
load. Publication uses a second load, possibly separated by a compiler fence. -/
namespace Solver.Machine.Transaction.Slot
open Solver.Core Solver.EndToEnd

structure Layout where
  bits : Nat
  stride : Nat
  offset : Nat
  width : Nat

def Layout.check (l : Layout) : Bool :=
  decide (0 < l.bits ∧ 0 < l.width ∧ l.offset + l.width ≤ l.stride)

structure Samples where
  shift : Nat
  producer : Nat
  consumer : Nat
  reload : Nat
  physical : PhysAddr
  bus : Iova

variable (l : Layout) (x : Samples) (b : Binding)

def capacity := 2 ^ x.shift
def modulus := 2 ^ l.bits
def used := (x.producer + modulus l - x.consumer) % modulus l
def index := x.producer &&& (capacity x - 1)
def published := (x.reload + 1) % modulus l
def displacement := index x * l.stride + l.offset

/-- The taken unsigned branch, defined shift and actual address binding.
Stability of the two producer reads is a separate interference obligation. -/
structure Bound : Prop where
  shift : x.shift < l.bits
  producer : x.producer < modulus l
  consumer : x.consumer < modulus l
  room : used l x < capacity x
  width : b.descriptorWidth = l.width
  physical : b.descriptor.toNat = x.physical.toNat + displacement l x
  bus : b.descriptorIova.toNat = x.bus.toNat + displacement l x
  physicalFits : x.physical.toNat + capacity x * l.stride ≤ 2^64
  busFits : x.bus.toNat + capacity x * l.stride ≤ 2^64

/-- No still-occupied slot is reused. The wrapped increment advertises
exactly this slot, and every selected byte lies in both address ranges. -/
structure Correct : Prop where
  advertised : (published l x + capacity x - 1) % capacity x = index x
  fresh : ∀ i, i < used l x → (x.consumer + i) % capacity x ≠ index x
  inside : ∀ i, i < b.descriptorWidth →
    x.physical.toNat ≤ b.descriptor.toNat + i ∧
    b.descriptor.toNat + i < x.physical.toNat + capacity x * l.stride ∧
    b.descriptor.toNat + i < 2^64 ∧
    x.bus.toNat ≤ b.descriptorIova.toNat + i ∧
    b.descriptorIova.toNat + i < x.bus.toNat + capacity x * l.stride ∧
    b.descriptorIova.toNat + i < 2^64

private theorem cancel {a i j n : Nat} (hi : i < n) (hj : j < n)
    (h : (a + i) % n = (a + j) % n) : i = j := by
  have rem := Nat.mod_lt a (by omega : 0 < n)
  rw [← Nat.mod_add_mod, ← Nat.mod_add_mod a n j] at h
  have eq := Nat.add_mod_eq_add_mod_right (n - a % n) h
  rw [show a % n + i + (n - a % n) = i + n by omega,
      show a % n + j + (n - a % n) = j + n by omega,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at eq
  exact eq

theorem correct (layout : l.check = true) (h : Bound l x b) (stable : x.reload = x.producer) :
    Correct l x b := by
  have pos : 0 < capacity x := Nat.pow_pos (by decide)
  have div : capacity x ∣ modulus l := Nat.pow_dvd_pow 2 (Nat.le_of_lt h.shift)
  have idx : index x = x.producer % capacity x := Nat.and_two_pow_sub_one_eq_mod _ _
  constructor
  · rw [idx, published, stable, Nat.add_sub_assoc pos, ← Nat.mod_add_mod _ (capacity x),
        Nat.mod_mod_of_dvd _ div, Nat.mod_add_mod,
        show x.producer + 1 + (capacity x - 1) = x.producer + capacity x by omega,
        Nat.add_mod_right]
  · have endPos : (x.consumer + used l x) % capacity x = index x := by
      rw [idx, used, ← Nat.add_mod_mod _ _ (capacity x), Nat.mod_mod_of_dvd _ div,
          Nat.add_mod_mod,
          Nat.add_sub_of_le (by have := h.consumer; omega),
          Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero, Nat.mod_mod]
    intro i hi same
    exact Nat.ne_of_lt hi (cancel (Nat.lt_trans hi h.room) h.room (same.trans endPos.symm))
  · have bound : (index x + 1) * l.stride ≤ capacity x * l.stride :=
      Nat.mul_le_mul_right _ (by rw [idx]; exact Nat.mod_lt _ pos)
    rw [Nat.add_mul, Nat.one_mul] at bound
    have fits := (of_decide_eq_true layout).2.2
    have := h.physicalFits
    have bus := h.busFits
    intro i hi
    rw [h.width] at hi
    rw [h.physical, h.bus, displacement]
    omega

open Publication
variable (regs : Registers) (p : Program) (payload ram : PhysicalMemory)

/-- The software implementation must keep the producer stable across
the reload on each submission that can reach a fetch. -/
def stableReads : Contract target where
  pre _ := True
  post s := ∀ t, (machine b regs p payload).step s
    (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) t →
    x.reload = x.producer
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

def observations : List Assumption :=
  [requiresContract (machine b regs p payload) (start p ram) "producer stability"
    (stableReads x b regs p payload)]

def sampled (s : World) : Prop :=
  Correct l x b ∧ ∀ k u,
    Steps (Memory.semantics base .device) s (List.replicate k .tau) u →
    ∀ i : Nat, i < b.descriptorWidth →
      let addr := b.descriptor + i.toUInt64
      Memory.dmaView (P := base) (m := .device) u addr = payload addr

def reads : Contract target where
  pre _ := True
  post s := ∀ t, (machine b regs p payload).step s
    (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) t →
    sampled l x b payload s
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

theorem reads_satisfied {n : Nat} (layout : l.check = true) (bound : Bound l x b)
    (ok : check p n = true) (h : AllAssumptionsHold (observations x b regs p payload ram)) :
    ContractSatisfied (machine b regs p payload) (start p ram) (reads l x b regs p payload) where
  initPre := trivial
  stepGuar _ _ _ _ _ := trivial
  traceOk _ _ _ := trivial
  reachPost s hr t hs :=
    ⟨correct l x b layout bound (h.1.reachPost s hr t hs),
      fun _ _ wait i hi => fetch b regs p payload ram ok hr hs wait i hi⟩

/-- One execution gives ordered publication of the indexed field and
retirement. The address binding is explicit. The projected device is
fixed by the program. Refinement of external devices remains open. -/
def cycle (policy : OrderPolicy) : Prop :=
  noAccessAfterFree (machine b regs p payload) (start p ram) (allocation b) ∧
  ∀ tr s t, Steps (machine b regs p payload) (start p ram) tr s →
    (machine b regs p payload).step s
      (.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)) t →
    ((submission policy).map (Action.label b regs)).Sublist tr ∧ sampled l x b payload s

theorem verified (policy : OrderPolicy) {n : Nat} (layout : l.check = true)
    (bound : Bound l x b) (ok : check p n = true) (ordered : checkOrder policy p n = true)
    (h : AllAssumptionsHold (observations x b regs p payload ram)) :
    cycle l x b regs p payload ram policy := by
  have proj := Publication.projection b regs p payload
  refine proj.dischargeJoint (init := start p ram) (name := "indexed publication")
    (left := []) (right := observations x b regs p payload ram) (rest := [])
    (outer := orderedRetirement policy b regs p) (inner := reads l x b regs p payload)
    ?_ (fun _ => ordered_retirement policy b regs p ok ordered)
    (reads_satisfied l x b regs p payload ram layout bound ok)
    (allAssumptionsHold_append (ys := []) h trivial)
  intro ledger
  obtain ⟨outer, inner⟩ := joint_satisfied.mp ledger.1
  constructor
  · intro s hr freed label t step
    have clean := (outer.reachPost s hr).2 freed [label] _ (Steps.single (proj step))
    have avoid := clean.2 label (by simp)
    cases label with
    | tau => exact avoid
    | vis e => cases e <;> exact avoid
  · intro tr s t path step
    have order := (outer.traceOk tr s path).1
    exact ⟨fetch_prefix policy b regs p order (proj.trace path) (proj step),
      inner.reachPost s ⟨_, path⟩ t step⟩

/-- A completed cycle contains a real fetch. A different advertised slot
therefore contradicts the property even when the control stream is intact. -/
theorem wrong_slot (policy : OrderPolicy) (done : completeCycle p = true)
    (wrong : (published l x + capacity x - 1) % capacity x ≠ index x) :
    ¬ cycle l x b regs p payload ram policy := by
  intro good
  obtain ⟨t, path, _⟩ := complete b regs p payload ram done
  let fetchLabel := Label.vis (.dmaRead b.dev b.descriptorIova b.descriptor b.descriptorWidth)
  have absent {s u : World} {pre tr : Trace}
      (prior : Steps (machine b regs p payload) (start p ram) pre s)
      (suffix : Steps (machine b regs p payload) s tr u) : fetchLabel ∉ tr := by
    induction suffix generalizing pre with
    | refl => simp
    | step first _ ih =>
      intro mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact wrong (good.2 _ _ _ prior first).2.1.advertised
      · exact ih (prior.trans (.single first)) later
  apply absent (.refl _) path
  apply List.mem_map.mpr
  exact ⟨.advance .posted, by simp [throughRaise], rfl⟩

end Solver.Machine.Transaction.Slot
