import Solver.Binary.Artifact
import Solver.Certificate.LinkedStack
import Solver.Certificate.LinkedValue

/-! Relate the instruction views used in linked certificates to the exact
slice used by graph lifting. A classifier may reject an operation, but may
not change its operands or the PC increment. -/
namespace Solver.Binary.Refinement
open Solver.Certificate Solver.Machine.Image X86

theorem user_length {bs : List UInt8} {i : Instr}
    (ok : decode bs = some (.user i)) : i.len = bs.length := by
  unfold decode at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, ok⟩ := ok
  split at ok
  · cases ok
  simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_, _, eq⟩ := ok
  cases eq
  rfl

theorem flow_decode {bs : List UInt8} {a : LinkedFlow.Action}
    (ok : LinkedFlow.decode bs = some a) :
    decode bs = some (.user ⟨a.op, bs.length⟩) := by
  unfold LinkedFlow.decode at ok
  split at ok <;> try contradiction
  next i dec =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure] at ok
    obtain ⟨_, _, _, valid, eq⟩ := ok
    cases eq
    split at valid <;> try contradiction
    next h =>
      rw [of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, ← user_length dec]
      exact dec

private theorem fetch_length (m : Solver.Core.PhysicalMemory) (pc n : Nat) :
    (fetch m pc n).length = n := by
  induction n generalizing pc <;> simp_all [fetch]

/-- The saved call context selects a window. Every issued transition uses
exactly the ISA step of that window, including both branches and returns. -/
theorem flow_step {g : LinkedFlow.Code} {s t : LinkedFlow.State}
    (ok : LinkedFlow.issue g s = some t) :
    ∃ n i, decode (fetch s.memory (LinkedFlow.cpu s).rip.toNat n) = some (.user i) ∧
      i.len = n ∧ LinkedFlow.cpu t = X86.step i (LinkedFlow.cpu s) := by
  simp only [LinkedFlow.issue, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at ok
  obtain ⟨_, _, _, _, bs, _, a, dec, rfl⟩ := ok
  have same := flow_decode dec
  rw [fetch_length] at same
  refine ⟨bs.length, _, same, rfl, ?_⟩
  simp [LinkedFlow.cpu, LinkedFlow.retire]

/-- The stack view stops before a system entry. Every instruction it
actually issues agrees with the shared decode and PC increment. -/
theorem stack_step {g : LinkedStack.Graph} {s t : LinkedStack.State}
    (ok : LinkedStack.issue g s = some t) :
    ∃ n i, decode (fetch s.memory (LinkedStack.cpu s).rip.toNat n) = some (.user i) ∧
      i.len = n ∧ LinkedStack.cpu t = X86.step i (LinkedStack.cpu s) := by
  simp only [LinkedStack.issue, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, _, _, bs, _, ok⟩ := ok
  split at ok <;> try contradiction
  next notTrap =>
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨a, dec, rfl⟩ := ok
    unfold LinkedStack.decode at dec
    rw [ite_eq_right notTrap] at dec
    split at dec <;> try contradiction
    next i same =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure] at dec
      obtain ⟨_, _, _, valid, eq⟩ := dec
      cases eq
      split at valid <;> try contradiction
      next h =>
        have len := (user_length same).trans (fetch_length ..)
        refine ⟨bs.length, i, same, len, ?_⟩
        simp only [LinkedStack.cpu, LinkedStack.retire, ite_true, of_decide_eq_true h, ← len]

/-- System entry and scalar setup share the architectural transition and
label. The remaining cut lengths are private certificate state. -/
theorem value_step {s t : LinkedValue.System} {l : Solver.Core.Label}
    (ok : LinkedValue.issue s = some (l, t)) :
    ∃ n op, decode (fetch s.memory (LinkedValue.arch s).isa.rip.toNat n) = some op ∧
      (match op with | .user i => i.len | .trap => 2) = n ∧
      effect op 0 (LinkedValue.arch s) = (l, LinkedValue.arch t) := by
  unfold LinkedValue.issue at ok
  split at ok <;> try contradiction
  next n ns _ =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_, _, op, dec, _, _, rfl, rfl⟩ := ok
    refine ⟨n, op, dec, ?_, by simp [LinkedValue.arch, LinkedValue.put]⟩
    cases op with
    | user i => exact (user_length dec).trans (fetch_length ..)
    | trap =>
      unfold decode at dec
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at dec
      obtain ⟨_, _, dec⟩ := dec
      split at dec
      · next eq =>
        have len := congrArg List.length (eq_of_beq eq)
        rw [fetch_length] at len
        exact len.symm
      · simp [Option.bind_eq_some_iff, pure] at dec

/-- A legacy leaf receipt uses a 15-byte lookahead. Require the exact
slice to determine the same operation and length at every proposed cut,
including the last RET. No lookahead bytes enter the lifted body. -/
def agrees (extra : List UInt8) : Control.Body → Bool
  | [] => true
  | b :: rest =>
    match LinkedLeaf.decode ((b ++ rest.flatten ++ extra).take 15) with
    | none => false
    | some (op, n) =>
      n == b.length && op.isNone == rest.isEmpty &&
      decide (decode b = some (.user ⟨op.elim Op.ret LinkedLeaf.Scalar.op, n⟩)) &&
      agrees extra rest

def Aligned (xs : Control.Body) (extra : List UInt8) : Prop :=
  ∀ pre b rest, xs = pre ++ b :: rest → ∃ op,
    LinkedLeaf.decode ((b ++ rest.flatten ++ extra).take 15) = some (op, b.length) ∧
    op.isNone = rest.isEmpty ∧
    decode b = some (.user ⟨op.elim Op.ret LinkedLeaf.Scalar.op, b.length⟩)

theorem aligned {xs : Control.Body} {extra : List UInt8} (ok : agrees extra xs = true) :
    Aligned xs extra := by
  rintro pre b rest rfl
  induction pre with
  | nil =>
    simp only [List.nil_append, agrees] at ok
    split at ok <;> try contradiction
    next op n dec =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨rfl, last⟩, same⟩, _⟩ := ok
      exact ⟨op, dec, last, same⟩
  | cons x pre ih =>
    simp only [List.cons_append, agrees] at ok
    split at ok <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp ok).2

open Artifact

/-- The data-memory frame applies on the same loaded file as the control
receipt. The last fourteen bytes are mapped but outside the function. -/
def Leaf (f : File) (pc size : Nat) (xs : Control.Body) (extra : List UInt8) : Prop :=
  Linked f pc size xs ∧ extra.length = 14 ∧ Aligned xs extra ∧
  ∃ img, parse f.bytes false = some img ∧ ∀ s : LinkedLeaf.State,
    LinkedLeaf.done s = false → (LinkedLeaf.cpu s).stopped = false →
    (LinkedLeaf.cpu s).rip.toNat = pc →
    let t := { s with memory := load img s.memory }
    Solver.Core.ContractSatisfied LinkedLeaf.machine t (LinkedLeaf.contract t xs.length)

theorem leaf {f : File} {img : Image} {r : Mapping} {pc size : Nat}
    {xs : Control.Body} {extra : List UInt8}
    (control : Linked f pc size xs)
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + (size + 14) ≤ r.base + r.len)
    (raw : f.slice (r.off + (pc-r.base)) (size + 14) = xs.flatten ++ extra)
    (len : extra.length = 14)
    (ok : agrees extra xs = true)
    (checked : LinkedLeaf.check pc (xs.flatten ++ extra) xs.length = true) :
    Leaf f pc size xs extra := by
  refine ⟨control, len, aligned ok, img, parsed, ?_⟩
  intro s start live rip t
  apply LinkedLeaf.verified checked t start live rip
  rw [List.length_append, control.1.2.1, len]
  exact (fetch_slice valid mem (load_loaded (parse_check parsed) s.memory)
    extent.1 extent.2).trans raw

end Solver.Binary.Refinement
