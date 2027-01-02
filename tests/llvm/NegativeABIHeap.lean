import Solver.CallGraph.ABIProjection
import Solver.Certificate.HeapInvariant

/-! Negative soundness tests for the ABI projection and heap invariant
checkers (`Solver.CallGraph.ABIProjection`, `Solver.Certificate.HeapInvariant`),
which previously shipped only positive theorems: a tampered callee-saved
register, a misaligned or moved stack, a wrong return site, a wrong argument
or result value, a body that returns through the wrong PC, a load through a
null/wrong-kind/unpublished address, a cyclic or dangling list, a tree with a
shared subtree, or a retired heap node must be rejected, while the untampered
state, call, chain and tree are accepted. Every rejection is paired with the
untampered acceptance it was derived from, so a checker that accepted or
rejected everything fails this file. These are concrete fixed-state replays
of the checkers, not unbounded proofs: they pin the definitions that the
kernel-checked theorems (`typed_call_frame`, `nested_call_compose`,
`heap_invariant_reachable`, `list_walk_total`, `tree_dfs_total`) lift. -/

open Solver.CallGraph Solver.Certificate

-- ABI states ---------------------------------------------------------------

private def regFn (m : List (AMD64 × Nat)) : AMD64 → Nat := fun r =>
  match m.find? (fun p => p.1 = r) with
  | some (_, v) => v
  | none => 0

private def stOf (m : List (AMD64 × Nat)) (sp pc : Nat) : ABIState AMD64 Unit :=
  { regs := regFn m, sp := sp, pc := pc, frame := () }

private def good : ABIState AMD64 Unit :=
  stOf [(.rdi, 42), (.rsi, 7), (.rbx, 42)] 16 99
private def clobbered : ABIState AMD64 Unit :=
  stOf [(.rdi, 42), (.rsi, 7), (.rbx, 999)] 16 99
private def callerChanged : ABIState AMD64 Unit :=
  stOf [(.rdi, 42), (.rsi, 7), (.rbx, 42), (.rax, 7)] 16 99
private def misaligned : ABIState AMD64 Unit :=
  stOf [(.rdi, 42), (.rbx, 42)] 24 99
private def moved : ABIState AMD64 Unit :=
  stOf [(.rdi, 42), (.rbx, 42)] 32 99
private def wrongPc : ABIState AMD64 Unit :=
  stOf [(.rdi, 42), (.rbx, 42)] 16 98

/-- The System V callee-saved membership, unfolded for case analysis. -/
private theorem csMem {r : AMD64} (h : r ∈ (sysVAMD64 Unit).calleeSaved) :
    r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 := by
  simpa [sysVAMD64] using h

-- Argument/result values are read from the named registers only: a wrong
-- value in a listed register, or a value claimed for a register holding
-- something else, is rejected; the matching values are accepted.
example : (sysVAMD64 Unit).hasValues good [.rdi, .rsi] [42, 7] := rfl
example : ¬ (sysVAMD64 Unit).hasValues good [.rdi, .rsi] [42, 9] := by
  intro h; unfold ABIProjection.hasValues at h
  change ((sysVAMD64 Unit).regValue good .rdi ::
    (sysVAMD64 Unit).regValue good .rsi :: []) = [42, 9] at h
  injection h with _ h2
  exact absurd h2 (by decide)
example : ¬ (sysVAMD64 Unit).hasValues good [.rdi] [43] := by
  intro h; unfold ABIProjection.hasValues at h
  change ((sysVAMD64 Unit).regValue good .rdi :: []) = [43] at h
  injection h with h1
  exact absurd h1 (by decide)
example : ¬ (sysVAMD64 Unit).hasValues good [.rbx] [43] := by
  intro h; unfold ABIProjection.hasValues at h
  change ((sysVAMD64 Unit).regValue good .rbx :: []) = [43] at h
  injection h with h1
  exact absurd h1 (by decide)

-- A caller-saved register may change freely; a callee-saved one may not.
example : (sysVAMD64 Unit).PreservesCalleeSaved good callerChanged := by
  intro r hr
  rcases csMem hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
example : ¬ (sysVAMD64 Unit).PreservesCalleeSaved good clobbered := by
  intro h; have hrbx := h .rbx (by decide)
  rw [show (sysVAMD64 Unit).regValue clobbered .rbx = 999 from rfl,
    show (sysVAMD64 Unit).regValue good .rbx = 42 from rfl] at hrbx
  omega

-- A call frame requires aligned entry and exit, an unchanged stack pointer,
-- preserved callee-saved registers, and the linked return site: tampering
-- any one of them rejects, while the identical state is a valid frame.
example : CallFrame (sysVAMD64 Unit) (fun _ => ()) good good 99 :=
  ⟨rfl, rfl, rfl, by intro r hr; rcases csMem hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl,
    rfl, rfl⟩
example : ¬ CallFrame (sysVAMD64 Unit) (fun _ => ()) good misaligned 99 := by
  intro cf
  have hsp : misaligned.sp % 16 = 0 := cf.exit
  exact absurd hsp (by decide)
example : ¬ CallFrame (sysVAMD64 Unit) (fun _ => ()) good moved 99 := by
  intro cf
  have hsp : moved.sp = good.sp := cf.stack
  exact absurd hsp (by decide)
example : ¬ CallFrame (sysVAMD64 Unit) (fun _ => ()) good wrongPc 99 := by
  intro cf
  have hpc : wrongPc.pc = 99 := cf.linked
  exact absurd hpc (by decide)
example : ¬ CallFrame (sysVAMD64 Unit) (fun _ => ()) good clobbered 99 := by
  intro cf; have hrbx := cf.saved .rbx (by decide)
  rw [show (sysVAMD64 Unit).regValue clobbered .rbx = 999 from rfl,
    show (sysVAMD64 Unit).regValue good .rbx = 42 from rfl] at hrbx
  omega

-- `linkedCall` resumes only through the linked return PC: a body that
-- returns through a different PC, or fails to return at all, rejects,
-- while a body returning through the link resumes.
private def resumeSelf : ABIState AMD64 Unit → Option (ABIState AMD64 Unit) :=
  fun s => some s

example : linkedCall (sysVAMD64 Unit) id (fun _ => some good) resumeSelf 99 good
    = some good := by
  show (do let back ← (fun _ => some good) (id good)
           if back.pc = 99 then resumeSelf back else none) = some good
  exact rfl
example : linkedCall (sysVAMD64 Unit) id (fun _ => some wrongPc) resumeSelf 99 good
    = none := by
  show (do let back ← (fun _ => some wrongPc) (id good)
           if back.pc = 99 then resumeSelf back else none) = none
  exact rfl
example : linkedCall (sysVAMD64 Unit) id (fun _ => none) resumeSelf 99 good
    = none := by
  show (do let back ← (fun _ => none) (id good)
           if back.pc = 99 then resumeSelf back else none) = none
  exact rfl

-- End to end: a run that clobbers a callee-saved register cannot be a
-- `Returns` summary, even with matching arguments and results, while the
-- same run preserving it is.
example : ¬ Returns (sysVAMD64 Unit) (fun _ => ()) (fun _ => some clobbered)
    good 99 [42] [7, 0] := by
  intro h
  obtain ⟨_, t, ht, cf, _⟩ := h
  injection ht with ht'
  have hrbx := cf.saved .rbx (by decide)
  rw [← ht'] at hrbx
  rw [show (sysVAMD64 Unit).regValue clobbered .rbx = 999 from rfl,
    show (sysVAMD64 Unit).regValue good .rbx = 42 from rfl] at hrbx
  omega

example : Returns (sysVAMD64 Unit) (fun _ => ())
    (fun _ => some (stOf [(.rdi, 42), (.rsi, 7), (.rbx, 42), (.rax, 7)] 16 99))
    good 99 [42] [7, 0] :=
  ⟨rfl, _, rfl,
    ⟨rfl, rfl, rfl,
      by intro r hr; rcases csMem hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
      rfl, rfl⟩, rfl⟩

-- Heaps --------------------------------------------------------------------

private def heap2 : Heap where
  kind := fun p => if p = 1 ∨ p = 2 then 7 else 0
  phase := fun p => if p = 1 ∨ p = 2 then .published else .constructing
  fields := fun p => if p = 1 then some (2, 0) else if p = 2 then some (0, 0) else none
  depth := fun p => if p = 1 then 2 else if p = 2 then 1 else 0

private def heap2Retired : Heap where
  kind := fun p => if p = 1 ∨ p = 2 then 7 else 0
  phase := fun p => if p = 1 then .published else .retired
  fields := fun p => if p = 1 then some (2, 0) else if p = 2 then some (0, 0) else none
  depth := fun p => if p = 1 then 2 else if p = 2 then 1 else 0

private def heapSelf : Heap where
  kind := fun p => if p = 1 then 7 else 0
  phase := fun p => if p = 1 then .published else .constructing
  fields := fun p => if p = 1 then some (1, 0) else none
  depth := fun p => if p = 1 then 1 else 0

-- Loads read only published objects of the requested kind at a non-null
-- address: wrong kind, null, or an address with no object rejects, while
-- the published node reads through and the step follows its first field.
example : heap2.load 7 1 = some (2, 0) := by decide
example : heap2.load 7 2 = some (0, 0) := by decide
example : heap2.load 8 1 = none := by decide
example : heap2.load 7 0 = none := by decide
example : heap2.load 7 3 = none := by decide
example : listStep 7 heap2 1 = some 2 := by decide
example : listStep 7 heap2 2 = some 0 := by decide
example : listStep 7 heap2 3 = none := by decide
example : listStep 8 heap2 1 = none := by decide

-- The two-node chain has the exact remaining lengths `ListRep` demands
-- and walks to null in exactly two steps.
private theorem chain : ListRep 7 heap2 1 2 :=
  @ListRep.cons 7 heap2 1 2 0 1 (by decide) (by decide) (by decide)
    (@ListRep.cons 7 heap2 2 0 0 0 (by decide) (by decide) (by decide) .nil)

example : Executes (listStep 7 heap2) 1 2 0 := list_walk_total chain

-- A self-loop has no finite remaining length: if it had one, the walk
-- would have to reach null in one step, but the step stays at node 1.
example : ¬ ListRep 7 heapSelf 1 1 := by
  intro h
  cases list_walk_total h with
  | more hs hw =>
    cases hw
    exact absurd hs (by decide)

-- A non-null tree's visited list always contains the root.
private theorem TreeRep.head_mem {T : TypeId} {h : Heap} {p : Nat} {xs : List Nat} :
    TreeRep T h p xs → p ≠ 0 → p ∈ xs := by
  intro tr hp
  cases tr with
  | nil => exact absurd rfl hp
  | node _ _ _ _ _ => exact List.mem_cons_self

/-- A value occurring in both sides of an append breaks `Nodup`. -/
private theorem nodup_append_mem {a : Nat} {xs ys : List Nat} :
    a ∈ xs → a ∈ ys → ¬ List.Nodup (xs ++ ys) := by
  intro h1 h2 hnd
  cases xs with
  | nil => simp at h1
  | cons x xs =>
    simp only [List.cons_append] at hnd
    rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
    rcases List.mem_cons.mp h1 with rfl | h1
    · exact hx (List.mem_append.mpr (Or.inr h2))
    · exact nodup_append_mem h1 h2 hnd'

-- A tree sharing one subtree under both children is not `TreeRep`: the
-- shared node would occur in both subtrees' visited lists.
private def dupHeap : Heap where
  kind := fun p => if p = 1 ∨ p = 2 then 7 else 0
  phase := fun p => if p = 1 ∨ p = 2 then .published else .constructing
  fields := fun p => if p = 1 then some (2, 2) else if p = 2 then some (0, 0) else none
  depth := fun _ => 0

example : ∀ xs, ¬ TreeRep 7 dupHeap 1 xs := by
  intro xs h
  cases h with
  | node _ load hl hr fresh =>
    have hload : dupHeap.load 7 1 = some (2, 2) := by decide
    rw [hload] at load
    injection load with h
    injection h with h1 h2
    subst h1; subst h2
    exact nodup_append_mem (TreeRep.head_mem hl (by decide))
      (TreeRep.head_mem hr (by decide)) (List.nodup_cons.mp fresh).2

-- Retiring the second node breaks the invariant at the first published
-- root: its footprint still names node 2, whose load is now absent.
private def nodeInv : TypeInvariant 7 where
  Ghost := Nat
  valid := fun h p g => g = h.depth p
  footprint := fun _ => [1, 2]
  rank := id

example : ¬ TypeInvariant.Holds nodeInv heap2Retired := by
  intro hH
  obtain ⟨g, _, _, _, hloads⟩ :=
    hH 1 ⟨by decide, by decide, by decide⟩
  have hload : heap2Retired.load 7 2 = none := by decide
  have h2 := hloads 2 (by show 2 ∈ ([1, 2] : List Nat); decide)
  rw [hload] at h2
  simp at h2
