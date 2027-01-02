import Solver.Core.Step

/-! A type-indexed heap view. Zero is null. A missing field pair denotes
an unreadable object. The second pointer is unused for singly linked lists. -/
namespace Solver.Certificate

abbrev TypeId := Nat

inductive ObjectPhase where
  | constructing | published | retired
  deriving DecidableEq

structure Heap where
  kind : Nat → TypeId
  phase : Nat → ObjectPhase
  fields : Nat → Option (Nat × Nat)
  depth : Nat → Nat

def Heap.Published (h : Heap) (T : TypeId) (p : Nat) : Prop :=
  p ≠ 0 ∧ h.kind p = T ∧ h.phase p = .published

def Heap.load (h : Heap) (T : TypeId) (p : Nat) : Option (Nat × Nat) :=
  if p ≠ 0 ∧ h.kind p = T ∧ h.phase p = .published then h.fields p else none

structure TypeInvariant (T : TypeId) where
  Ghost : Type
  valid : Heap → Nat → Ghost → Prop
  footprint : Ghost → List Nat
  rank : Ghost → Nat

variable {T : TypeId} {h k : Heap} {p n : Nat}

/-- Check every published root, including roots other than the writer's
target. In particular, retiring an object can break an incoming edge. -/
def TypeInvariant.Holds (I : TypeInvariant T) (h : Heap) : Prop :=
  ∀ p, h.Published T p → ∃ g, I.valid h p g ∧ I.rank g = h.depth p ∧
    p ∈ I.footprint g ∧ ∀ q ∈ I.footprint g, (h.load T q).isSome = true

abbrev Writer := Heap → Heap → Prop

def PreservesInv (I : TypeInvariant T) (w : Writer) : Prop :=
  ∀ h k, I.Holds h → w h k → I.Holds k

/-- The image is indexed by the *original* writer list. There is no
constructor for an unchecked writer, even if it is rarely executed. -/
inductive CheckedImage (I : TypeInvariant T) : List Writer → Prop where
  | nil : CheckedImage I []
  | cons {w ws} : PreservesInv I w → CheckedImage I ws → CheckedImage I (w :: ws)

def ImageStep (ws : List Writer) (h k : Heap) : Prop := ∃ w ∈ ws, w h k

inductive HeapReachable (ws : List Writer) (start : Heap) : Heap → Prop where
  | init : HeapReachable ws start start
  | step {h k : Heap} : HeapReachable ws start h → ImageStep ws h k → HeapReachable ws start k

variable {I : TypeInvariant T} {ws : List Writer}

theorem CheckedImage.preserve (checked : CheckedImage I ws)
    (ok : I.Holds h) (step : ImageStep ws h k) : I.Holds k := by
  obtain ⟨w, mem, edge⟩ := step
  induction checked with
  | nil => contradiction
  | cons proof _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact proof h k ok edge
    · exact ih tail

theorem heap_invariant_reachable (checked : CheckedImage I ws) (init : I.Holds h)
    (path : HeapReachable ws h k) : I.Holds k := by
  induction path with
  | init => exact init
  | step _ edge ih => exact checked.preserve ih edge

/-- Whole-machine use also requires coverage of all transitions. Only a
step which leaves the entire projection unchanged can skip the image. -/
theorem heap_invariant_machine {P : Solver.Core.Platform} {M : Solver.Core.MachineSemantics P}
    (view : Solver.Core.MachineState P → Heap) (checked : CheckedImage I ws)
    (covers : ∀ s l t, M.step s l t → view s = view t ∨ ImageStep ws (view s) (view t))
    {s t} (init : I.Holds (view s)) (path : Solver.Core.Reachable M s t) :
    I.Holds (view t) := by
  apply Solver.Core.Reachable.invariant_induction (Inv := fun x => I.Holds (view x))
    init _ t path
  intro x l y ok step
  rcases covers x l y step with same | edge
  · exact same ▸ ok
  · exact checked.preserve ok edge

/-- Exact remaining length at each non-null address rules out revisits. -/
inductive ListRep (T : TypeId) (h : Heap) : Nat → Nat → Prop where
  | nil : ListRep T h 0 0
  | cons {p q r n} : p ≠ 0 → h.load T p = some (q, r) →
      h.depth p = n + 1 → ListRep T h q n → ListRep T h p (n + 1)

/-- Exactly n successful steps of a deterministic, potentially faulting
operation. Failure (none) has no successor. -/
inductive Executes {S : Type} (step : S → Option S) : S → Nat → S → Prop where
  | done {s} : Executes step s 0 s
  | more {s u t n} : step s = some u → Executes step u n t → Executes step s (n + 1) t

def listStep (T : TypeId) (h : Heap) (p : Nat) := (h.load T p).map Prod.fst

theorem list_walk_total (rep : ListRep T h p n) : Executes (listStep T h) p n 0 := by
  induction rep with
  | nil => exact .done
  | cons _ load _ _ ih => exact .more (by simp [listStep, load]) ih

/-- A chain of `n` nodes that ends at `stop`: null, or the head of a circular
list. A finite derivation excludes any cycle that avoids `stop`. -/
inductive Segment (T : TypeId) (h : Heap) (stop : Nat) : Nat → Nat → Prop where
  | nil : Segment T h stop stop 0
  | cons {p q r n} : p ≠ stop → h.load T p = some (q, r) →
      Segment T h stop q n → Segment T h stop p (n + 1)

theorem segment_walk {stop : Nat} (rep : Segment T h stop p n) :
    Executes (listStep T h) p n stop := by
  induction rep with
  | nil => exact .done
  | cons _ load _ ih => exact .more (by simp [listStep, load]) ih

/-- The chain and its terminator determine the length. -/
theorem Segment.length_unique {stop m : Nat} (a : Segment T h stop p n)
    (b : Segment T h stop p m) : n = m := by
  induction a generalizing m with
  | nil =>
    cases b with
    | nil => rfl
    | cons ne => exact absurd rfl ne
  | cons ne load _ ih =>
    cases b with
    | nil => exact absurd rfl ne
    | cons _ load' tail =>
      rw [load] at load'
      cases load'
      rw [ih tail]

/-- Preorder addresses certify that the two subtrees are disjoint and
neither contains the root. Size counts non-null nodes only. -/
inductive TreeRep (T : TypeId) (h : Heap) : Nat → List Nat → Prop where
  | nil : TreeRep T h 0 []
  | node {p l r xs ys} : p ≠ 0 → h.load T p = some (l, r) →
      TreeRep T h l xs → TreeRep T h r ys → (p :: xs ++ ys).Nodup →
      TreeRep T h p (p :: xs ++ ys)

def pushRoot (p : Nat) (todo : List Nat) := if p = 0 then todo else p :: todo

def dfsStep (T : TypeId) (h : Heap) : List Nat → Option (List Nat)
  | [] => none
  | p :: todo => (h.load T p).map fun (l, r) => pushRoot l (pushRoot r todo)

/-- Sum of the sizes of all pending nonempty subtrees. -/
inductive Worklist (T : TypeId) (h : Heap) : List Nat → Nat → Prop where
  | nil : Worklist T h [] 0
  | cons {p xs todo n} : p ≠ 0 → TreeRep T h p xs → Worklist T h todo n →
      Worklist T h (p :: todo) (xs.length + n)

private theorem push_work {xs todo} (tree : TreeRep T h p xs) (tail : Worklist T h todo n) :
    Worklist T h (pushRoot p todo) (xs.length + n) := by
  cases tree with
  | nil => simpa [pushRoot] using tail
  | node nz load left right fresh =>
    rw [pushRoot, ite_eq_right nz]
    exact .cons nz (.node nz load left right fresh) tail

theorem worklist_total {todo} (work : Worklist T h todo n) :
    Executes (dfsStep T h) todo n [] := by
  induction n using Nat.strongRecOn generalizing todo with
  | ind n smaller =>
    cases work with
    | nil => exact .done
    | @cons p xs todo m nz tree rest =>
      cases tree with
      | nil => contradiction
      | @node _ l r left right _ load lt rt _ =>
        have pending := push_work lt (push_work rt rest)
        rw [List.length_append, List.length_cons, show left.length + 1 + right.length + m =
          left.length + (right.length + m) + 1 by omega]
        exact .more (by simp [dfsStep, load]) (smaller _ (by simp; omega) pending)

theorem tree_dfs_total {xs} (tree : TreeRep T h p xs) :
    Executes (dfsStep T h) (pushRoot p []) xs.length [] := by
  exact worklist_total (push_work tree .nil)

end Solver.Certificate
