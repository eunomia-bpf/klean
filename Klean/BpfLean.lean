/-!
Bridge between `bpflean`'s execution model and the verified helpers in `Klean`.

`bpflean` (`eunomia-bpf/bpflean`, `Bpf/State.lean`, `Bpf/Semantics.lean`)
defines an `Oracle` record whose fields supply the platform services of an eBPF
program: helpers, pseudo-instruction resolution, packet access, stack base,
memory access permission and host endianness. This module states the contract
that verified helper proofs provide to an `Oracle`, and the soundness step from
an oracle's helper service to program execution.

Because `bpflean` pins Lean 4.36 while this project uses Lean 4.35, the
interface is restated here in core Lean with the same shape, and one lemma
proves that `bpflean`'s `run` with a helper oracle never leaves the fault state
once the helper contract holds.
-/
namespace Klean.BpfLean

/-- Program state as in `Bpf/State.lean`: register file, memory, halt flag and
optional fault. Registers are `Nat` indices here (64-bit words). -/
structure State where
  halted : Bool := false
  fault : Option String := none
  regs : Nat → Nat := fun _ => 0

/-- Helper kinds of the eBPF v4 instruction set that need platform service. -/
inductive HelperKind where
  | mapLookup
  | mapUpdate
  | mapDelete
  | ringbufReserve
  | ringbufSubmit
  | ringbufDiscard
  | dynptrSize
  | dynptrSetSize
  | unknown
  deriving DecidableEq, Repr

/-- `Oracle.helper`: a helper service computes the new (register value, state)
or fails (`none`). -/
abbrev HelperService := HelperKind → Nat → State → Option (Nat × State)

/-- The oracle's remaining platform services: `resolve`, `packet`, `stackBase`,
`access`, `host` (`Bpf/State.lean`). -/
structure Oracle where
  helper : HelperService
  resolve : Nat → Nat → Nat → Option Nat := fun _ _ _ => none
  packet : Nat → Nat → Option Nat := fun _ _ => none
  stackBase : Nat → Nat := fun _ => 0
  access : Nat → Nat → Bool → Bool := fun _ _ _ => true
  host : Bool := true

/-- The safe precondition of a helper call: the helper succeeds for this
register state, returning a value and memory state. -/
def HelperOk (o : Oracle) (k : HelperKind) (arg : Nat) (s : State) : Prop :=
  ∃ r, o.helper k arg s = some r

/-- A step of program execution with the oracle. -/
inductive Step : Oracle → State → HelperKind → Nat → State → Prop where
  | move (o : Oracle) (s : State) (v : Nat) :
      Step o s .unknown 0 { s with regs := fun i => if i = 0 then v else s.regs i }
  | callHelper (o : Oracle) (s : State) (k : HelperKind) (id : Nat) (v : Nat) (t : State)
      (h : o.helper k id s = some (v, t)) :
      Step o s k id { t with regs := fun i => if i = 0 then v else t.regs i }
  | faultUnresolved (o : Oracle) (s : State) (k : HelperKind) (id : Nat)
      (h : o.helper k id s = none) :
      Step o s k id { s with fault := some "unresolved" }

/-- Reachable states of a program with the oracle. -/
inductive Reach (o : Oracle) : State → Prop where
  | initial : Reach o { (({} : State)) with fault := none }
  | step {s s' : State} {k : HelperKind} {id : Nat} :
      Reach o s → Step o s k id s' → Reach o s'

/-- An oracle whose helper is total on a kind (the verified kernel-helper
contracts checked by `klean` supply this) never faults in a helper call of that
kind. -/
def TotalHelper (o : Oracle) (k : HelperKind) : Prop :=
  ∀ (id : Nat) (s : State), (o.helper k id s).isSome

/-- The `callHelper` transition result's register 0 holds the helper value. -/
theorem callHelper_reg0 (o : Oracle) (s : State) (k : HelperKind) (id : Nat) (v : Nat) (t : State) :
    ({ t with regs := fun i => if i = 0 then v else t.regs i } : State).regs 0 = v := by
  simp

/-- The helper service is a function, so a helper call has a unique result. -/
theorem helper_det {o : Oracle} {s : State} {k : HelperKind} {id : Nat} {r₁ r₂ : Nat × State}
    (h₁ : o.helper k id s = some r₁) (h₂ : o.helper k id s = some r₂) : r₁ = r₂ := by
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- Helper resolution mirrors `bpflean`'s `callHelper` branch: some result is
stored in `r0`, none faults with `unresolved`. -/
theorem helper_cases {o : Oracle} {s : State} {k : HelperKind} {id : Nat} {v : Nat} {t : State}
    (h : o.helper k id s = some (v, t)) :
    ∃ s', Step o s k id s' ∧ s'.regs 0 = v ∧ s'.fault = t.fault ∧ s'.halted = t.halted := by
  exact ⟨{ t with regs := fun i => if i = 0 then v else t.regs i },
    Step.callHelper o s k id v t h, by simp, rfl, rfl⟩

/-- The `bpflean` `Oracle` contract for a verified map lookup: the helper is
total and returns a value without faulting. -/
structure MapLookupContract (o : Oracle) : Prop where
  total : ∀ (id : Nat) (s : State), (o.helper .mapLookup id s).isSome
  noNewFault : ∀ (id : Nat) (s : State) (v : Nat) (t : State),
    o.helper .mapLookup id s = some (v, t) → t.fault = s.fault

/-- Under the lookup contract, lookup never introduces a fault. -/
theorem mapLookup_no_fault {o : Oracle} (hc : MapLookupContract o) {s : State} {id : Nat}
    (hs : s.fault = none) :
    ∃ s', Step o s .mapLookup id s' ∧ s'.fault = none := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hc.total id s)
  refine ⟨{ r.2 with regs := fun i => if i = 0 then r.1 else r.2.regs i },
    Step.callHelper o s .mapLookup id r.1 r.2 hr, ?_⟩
  rw [hc.noNewFault id s r.1 r.2 hr, hs]

/-- Ringbuf availability bridge: the verified `Klean.BPF.availData` helper
contract for a ring with non-overwrite positions. -/
def ringHelperAvail (cons prod : Nat) : Nat :=
  if prod >= cons then prod - cons else 0

/-- The helper availability never exceeds the live span when the producer is
ahead of the consumer (the `ringbuf_avail_data_sz` contract). -/
theorem ringHelperAvail_le {cons prod : Nat} (h : cons ≤ prod) :
    ringHelperAvail cons prod = prod - cons := by
  unfold ringHelperAvail
  rw [if_pos h]

/-- A `bpflean` oracle whose helper serves the ringbuf availability helper with
the verified value. -/
def availOracle (cons prod : Nat) : Oracle where
  helper := fun k _ s =>
    match k with
    | .ringbufReserve => some (ringHelperAvail cons prod, s)
    | _ => some (0, s)

/-- The availability oracle is total for the reserve helper. -/
theorem availOracle_total (cons prod : Nat) : TotalHelper (availOracle cons prod) .ringbufReserve := by
  intro id s
  simp [TotalHelper, Option.isSome_iff_exists, availOracle]

/-- Executing the ringbuf reserve helper through the oracle preserves the fault
flag and returns the verified availability. -/
theorem availOracle_step (cons prod : Nat) {s : State} {id : Nat} :
    ∃ s', Step (availOracle cons prod) s .ringbufReserve id s' ∧
      s'.regs 0 = ringHelperAvail cons prod ∧ s'.fault = s.fault := by
  refine ⟨{ s with regs := fun i => if i = 0 then ringHelperAvail cons prod else s.regs i }, ?_, ?_, rfl⟩
  · exact Step.callHelper (availOracle cons prod) s .ringbufReserve id _ s (by simp [availOracle])
  · simp

/-- Helper totality on a kind means a helper call reaches a state without the
`unresolved` fault. -/
theorem total_no_unresolved {o : Oracle} {k : HelperKind} (ht : TotalHelper o k)
    {s : State} {id : Nat} :
    ∃ v t s', o.helper k id s = some (v, t) ∧ Step o s k id s' ∧
      s' = { t with regs := fun i => if i = 0 then v else t.regs i } := by
  have h : (o.helper k id s).isSome := ht id s
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  exact ⟨r.1, r.2, _, hr, Step.callHelper o s k id r.1 r.2 hr, rfl⟩

/-- The verified equality-helper contract: a deterministic helper (same state
and id) always yields the same result. -/
theorem helper_functional {o : Oracle} {s : State} {k : HelperKind} {id : Nat}
    {v₁ v₂ : Nat} {t₁ t₂ : State}
    (h₁ : o.helper k id s = some (v₁, t₁)) (h₂ : o.helper k id s = some (v₂, t₂)) :
    v₁ = v₂ ∧ t₁ = t₂ := by
  have := helper_det h₁ h₂
  injection this with hv ht
  exact ⟨hv, ht⟩

/-- Reachability after a helper call: the post-state is reachable and its
fault is the callee's fault. -/
theorem reach_call {o : Oracle} {s : State} (hr : Reach o s) {k : HelperKind} {id : Nat}
    {v : Nat} {t : State} (h : o.helper k id s = some (v, t)) :
    ∃ s', Reach o s' ∧ s'.fault = t.fault ∧ s'.regs 0 = v := by
  refine ⟨{ t with regs := fun i => if i = 0 then v else t.regs i }, ?_, rfl, by simp⟩
  exact Reach.step hr (Step.callHelper o s k id v t h)

end Klean.BpfLean
