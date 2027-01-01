import Solver.Core
import Solver.Machine.Interrupt
import Solver.Machine.DMA

/-! Byte-access ordering fragment. Instruction issue order comes from the
frontend. Translation, wider accesses, cache attributes, device register
effects and the mapping of source barriers to instructions require separate
refinement. A compiler barrier alone imposes no hardware drain. -/
namespace Solver.Machine.Memory
open Solver.Core

inductive MemoryModel where
  | sequential (cpu : CpuId)
  | sc
  | x86Tso
  | device
  deriving DecidableEq

def MemoryModel.kind : MemoryModel → MemoryModelKind
  | .sequential _ => .sequential
  | .sc => .sc
  | .x86Tso => .x86Tso
  | .device => .deviceOrdered

def MemoryModel.online (m : MemoryModel) (c : CpuId) : Prop :=
  match m with
  | .sequential only => c = only
  | _ => True

abbrev Write := PhysAddr × UInt8

structure Queues where
  stores : CpuId → List Write
  dirty : CpuId → List PhysAddr
  visible : PhysicalMemory
  posted : DeviceId → List Write
  readback : DeviceId → PhysAddr → Bool

def empty (ram : PhysicalMemory) (readback : DeviceId → PhysAddr → Bool) : Queues :=
  ⟨fun _ => [], fun _ => [], ram, fun _ => [], readback⟩

def platform (P : Platform) (m : MemoryModel) : Platform :=
  { P with MemoryState := Queues, memoryModel := m.kind }

def put {α β : Type} [DecidableEq α] (f : α → β) (i : α) (x : β) : α → β :=
  fun j => if j = i then x else f j

variable {P : Platform} {m : MemoryModel}
abbrev State (P : Platform) (m : MemoryModel) := MachineState (platform P m)

/-- Oldest first, so the last matching store wins. -/
def read (s : State P m) (c : CpuId) (a : PhysAddr) : UInt8 :=
  if m = .x86Tso then
    (s.memorySys.stores c).foldl (fun b w => if w.1 = a then w.2 else b) (s.memory a)
  else s.memory a

def commit (s : State P m) (c : CpuId) (a : PhysAddr) (b : UInt8) : State P m :=
  let q : Queues := s.memorySys
  let q' := if m = .device then { q with dirty := put q.dirty c (a :: q.dirty c) } else q
  { s with memory := put s.memory a b, memorySys := q' }

def issue (s : State P m) (c : CpuId) (a : PhysAddr) (b : UInt8) : State P m :=
  let q : Queues := s.memorySys
  if m = .x86Tso then
    { s with memorySys := { q with stores := put q.stores c (q.stores c ++ [(a,b)]) } }
  else commit s c a b

def dmaView (s : State P m) : PhysicalMemory :=
  if m = .device then s.memorySys.visible else s.memory

def loadOrder : AccessDomain → MemOrder → Prop
  | .normal, .none | .atomic, .relaxed | .atomic, .acquire | .atomic, .seqCst => True
  | _, _ => False

def storeOrder : AccessDomain → MemOrder → Prop
  | .normal, .none | .atomic, .relaxed | .atomic, .release | .atomic, .seqCst => True
  | _, _ => False

/-- Full CPU fences wait for this CPU's FIFO. Outbound DMA publication
waits for dirty bytes. Readback is addressed and cannot be a bare fence. -/
def fenceReady (q : Queues) (c : CpuId) : MemOrder → Prop
  | .compilerBarrier | .acquire | .release | .acqRel => True
  | .seqCst | .smpMb | .hwFence | .mfence => q.stores c = []
  | .dmaWmb => q.stores c = [] ∧ q.dirty c = []
  | _ => False

/-- LOCK is an indivisible update. This fragment uses the same strong
implementation for LLVM RMWs, retaining their distinct source order tags. -/
def rmwOrder : MemOrder → Prop
  | .locked | .relaxed | .acquire | .release | .acqRel | .seqCst => True
  | _ => False

inductive Step (P : Platform) (m : MemoryModel) : State P m → Label → State P m → Prop where
  | load (s : State P m) (onCPU : m.online c) (ok : loadOrder dom o) (a : PhysAddr) :
      Step P m s (.vis (.memRead c dom a 1 (read s c a).toUInt64 o)) s
  | store (s : State P m) (onCPU : m.online c) (ok : storeOrder dom o)
      (a : PhysAddr) (b : UInt8) (drain : o = .seqCst → s.memorySys.stores c = []) :
      Step P m s (.vis (.memWrite c dom a 1 b.toUInt64 o))
        (if o = .seqCst then commit s c a b else issue s c a b)
  | propagate (s : State P m) (tso : m = .x86Tso)
      (fifo : s.memorySys.stores c = (a,b) :: tail) :
      Step P m s .tau { s with memory := put s.memory a b, memorySys :=
        { s.memorySys with stores := put s.memorySys.stores c tail } }
  | rmw (s : State P m) (onCPU : m.online c) (ok : rmwOrder o)
      (a : PhysAddr) (b : UInt8) (drain : s.memorySys.stores c = []) :
      Step P m s (.vis (.atomicRMW c a 1 (s.memory a).toUInt64 b.toUInt64 o)) (commit s c a b)
  | fence (s : State P m) (onCPU : m.online c) (ready : fenceReady s.memorySys c o) :
      Step P m s (.vis (.fence c o)) s
  | publish (s : State P m) (dev : m = .device)
      (dirty : s.memorySys.dirty c = pre ++ a :: post) :
      Step P m s .tau { s with memorySys := { s.memorySys with
        dirty := put s.memorySys.dirty c (pre ++ post)
        visible := put s.memorySys.visible a (s.memory a) } }
  | postWrite (s : State P m) (dev : m = .device) (onCPU : m.online c)
      (d : DeviceId) (a : PhysAddr) (b : UInt8) :
      Step P m s (.vis (.mmioWrite c d a 1 b.toUInt64)) { s with memorySys :=
        { s.memorySys with posted := put s.memorySys.posted d (s.memorySys.posted d ++ [(a,b)]) } }
  | complete (s : State P m) (dev : m = .device) (fifo : s.memorySys.posted d = w :: tail) :
      Step P m s .tau { s with memorySys :=
        { s.memorySys with posted := put s.memorySys.posted d tail } }
  | mmioRead (s : State P m) (dev : m = .device) (onCPU : m.online c)
      (d : DeviceId) (a : PhysAddr) (b : UInt8)
      (drain : s.memorySys.readback d a = true → s.memorySys.posted d = []) :
      Step P m s (.vis (.mmioRead c d a 1 b.toUInt64)) s

def semantics (P : Platform) (m : MemoryModel) : MachineSemantics (platform P m) :=
  ⟨Step P m⟩

theorem sc_visible (s : State P .sc) (c j : CpuId) (a : PhysAddr) (b : UInt8) :
    read (issue s c a b) j a = b := by
  simp [read, issue, commit, put]

theorem tso_forward (s : State P .x86Tso) (c : CpuId) (a : PhysAddr) (b : UInt8) :
    read (issue s c a b) c a = b ∧ (issue s c a b).memory = s.memory := by
  simp [read, issue, put, List.foldl_append]

theorem tso_other (s : State P .x86Tso) (c j : CpuId) (a : PhysAddr) (b : UInt8)
    (other : j ≠ c) : read (issue s c a b) j a = read s j a := by
  simp [read, issue, put, other]

theorem dma_pending (s : State P .device) (c : CpuId) (a : PhysAddr) (b : UInt8) :
    dmaView (issue s c a b) a = dmaView s a ∧
    ¬ fenceReady (issue s c a b).memorySys c .dmaWmb ∧
    fenceReady (issue s c a b).memorySys c .compilerBarrier := by
  simp [dmaView, issue, commit, put, fenceReady]

theorem readback_drained {s t : State P .device} {c d a w b}
    (h : (semantics P .device).step s (.vis (.mmioRead c d a w b)) t)
    (flush : s.memorySys.readback d a = true) :
    s.memorySys.posted d = [] := by
  cases h with
  | mmioRead _ _ _ _ _ _ drain => exact drain flush

/-- A compiler barrier leaves a store buffered. A second CPU may still
observe the initial byte, while an MFENCE or locked update must wait. -/
theorem tso_buffered_trace (s : State P .x86Tso) (c j : CpuId) (other : j ≠ c)
    (a : PhysAddr) (b : UInt8) (clean : s.memorySys.stores j = []) :
    ∃ t, Steps (semantics P .x86Tso) s
      [.vis (.memWrite c .normal a 1 b.toUInt64 .none), .vis (.fence c .compilerBarrier),
       .vis (.memRead j .normal a 1 (s.memory a).toUInt64 .none)] t ∧
      ¬ fenceReady t.memorySys c .mfence ∧ t.memorySys.stores c ≠ [] := by
  let t := issue s c a b
  have stale : read t j a = s.memory a := by
    rw [show t = issue s c a b from rfl, tso_other _ _ _ _ _ other]
    simp [read, clean]
  refine ⟨t, ?_, by simp [t, issue, put, fenceReady]⟩
  have load : (semantics P .x86Tso).step t
      (.vis (.memRead j .normal a 1 (s.memory a).toUInt64 .none)) t := by
    rw [← stale]
    exact Step.load (c := j) (dom := .normal) (o := .none) t trivial trivial a
  exact Steps.step (Step.store (c := c) (dom := .normal) (o := .none) s trivial trivial a b (by simp))
    (Steps.step (Step.fence (c := c) (o := .compilerBarrier) t trivial trivial) (Steps.single load))

/-- Descriptor publication and completion of posted register writes are
independent. A completed readback can leave the DMA view unchanged. -/
theorem readback_without_publication (s : State P .device) (c : CpuId) (d : DeviceId)
    (a reg : PhysAddr) (b result : UInt8) (drained : s.memorySys.posted d = []) :
    ∃ t, Steps (semantics P .device) s
      [.vis (.memWrite c .normal a 1 b.toUInt64 .none),
       .vis (.mmioRead c d reg 1 result.toUInt64)] t ∧
      dmaView t a = dmaView s a ∧ ¬ fenceReady t.memorySys c .dmaWmb := by
  let t := issue s c a b
  have pending := dma_pending s c a b
  refine ⟨t, ?_, pending.1, pending.2.1⟩
  exact Steps.step (Step.store (c := c) (dom := .normal) (o := .none) s trivial trivial a b (by simp))
    (Steps.single (Step.mmioRead (c := c) t rfl trivial d reg result (fun _ => drained)))

/-- Publishing the dirty byte enables the outbound barrier. The barrier
does not require unrelated posted register writes to complete. -/
theorem dma_publication (s : State P .device) (c : CpuId) (a : PhysAddr) (b : UInt8)
    (clean : s.memorySys.dirty c = []) (emptyFIFO : s.memorySys.stores c = []) :
    ∃ t, Steps (semantics P .device) s
      [.vis (.memWrite c .normal a 1 b.toUInt64 .none), .tau, .vis (.fence c .dmaWmb)] t ∧
      dmaView t a = b ∧ t.memorySys.posted = s.memorySys.posted := by
  let u := issue s c a b
  have hd : u.memorySys.dirty c = [] ++ a :: [] := by
    simp [u, issue, commit, put, clean]
  let t : State P .device := { u with memorySys := { u.memorySys with
    dirty := put u.memorySys.dirty c []
    visible := put u.memorySys.visible a (u.memory a) } }
  have ready : fenceReady t.memorySys c .dmaWmb := by
    simp [t, u, fenceReady, put, issue, commit, emptyFIFO]
  refine ⟨t, ?_, by simp [dmaView, t, u, put, issue, commit]⟩
  exact Steps.step (Step.store (c := c) (dom := .normal) (o := .none) s trivial trivial a b (by simp))
    (Steps.step (Step.publish u rfl hd) (Steps.single (Step.fence t trivial ready)))

/-- Both queues matter at retirement, even when the next label is silent.
The byte can have different last CPU and device observations. -/
def DrainedAt (q : Queues) (a : PhysAddr) : Prop :=
  ∀ c, (∀ b, (a,b) ∉ q.stores c) ∧ a ∉ q.dirty c

def Stable (s : State P m) (a : PhysAddr) (ram dma : UInt8) : Prop :=
  DrainedAt s.memorySys a ∧ s.memory a = ram ∧ dmaView s a = dma

def WritesByte (a : PhysAddr) : Label → Prop
  | .vis (.memWrite _ _ x 1 _ _) | .vis (.atomicRMW _ x 1 _ _ _) => x = a
  | _ => False

variable {s t : State P m} {a : PhysAddr} {ram dma : UInt8}

private theorem commit_other (h : Stable s a ram dma) {x : PhysAddr} (hne : x ≠ a)
    (c : CpuId) (b : UInt8) : Stable (commit s c x b) a ram dma := by
  obtain ⟨hd, hr, hv⟩ := h
  by_cases dev : m = .device
  · subst m
    refine ⟨?_, by simp [commit, put, Ne.symm hne, hr], hv⟩
    intro j
    by_cases hj : j = c <;> simpa [commit, put, hj, Ne.symm hne] using hd j
  · simp [Stable, commit, dev, put, Ne.symm hne, hd, hr, dmaView] at hv ⊢
    exact hv

/-- Once both queues exclude the byte, even silent store propagation
and out-of-order DMA publication preserve its two observations. -/
theorem stable_step {l : Label} (hs : Step P m s l t)
    (h : Stable s a ram dma) (other : ¬ WritesByte a l) : Stable t a ram dma := by
  cases hs with
  | load | fence | mmioRead => exact h
  | @store c _ _ _ _ _ x b _ =>
    change x ≠ a at other
    split
    · exact commit_other h other _ _
    unfold issue
    split
    · refine ⟨?_, h.2.1, h.2.2⟩
      intro j
      by_cases hj : j = c <;> simpa [put, hj, Ne.symm other] using h.1 j
    · exact commit_other h other _ _
  | rmw => exact commit_other h other _ _
  | @propagate c x b tail _ tso fifo =>
    have hd := h.1 c
    rw [fifo] at hd
    have ne : a ≠ x := by
      intro eq
      exact hd.1 b (by simp [eq])
    refine ⟨?_, by simp [put, ne, h.2.1], ?_⟩
    · intro j
      by_cases hj : j = c
      · subst j
        simp only [put]
        exact ⟨fun y hy => hd.1 y (List.mem_cons_of_mem _ hy), hd.2⟩
      · simpa [put, hj] using h.1 j
    · simpa [dmaView, tso, put, ne] using h.2.2
  | @publish c pre x post _ dev dirty =>
    have hd := h.1 c
    rw [dirty] at hd
    have ne : a ≠ x := by
      intro eq
      exact hd.2 (by simp [eq])
    refine ⟨?_, h.2.1, ?_⟩
    · intro j
      by_cases hj : j = c
      · subst j
        simp only [put]
        simp only [List.mem_append, List.mem_cons, not_or] at hd
        exact ⟨hd.1, fun hy => (List.mem_append.mp hy).elim hd.2.1 hd.2.2.2⟩
      · simpa [put, hj] using h.1 j
    · simpa [dmaView, dev, put, ne] using h.2.2
  | postWrite | complete => exact ⟨h.1, h.2.1, h.2.2⟩

/-- An empty visible suffix alone cannot certify reclamation. -/
theorem late_store (s : State P .x86Tso) (c : CpuId) (a : PhysAddr) (b : UInt8)
    (clean : s.memorySys.stores c = []) (different : s.memory a ≠ b) :
    ∃ t, Step P .x86Tso (issue s c a b) .tau t ∧ t.memory a ≠ (issue s c a b).memory a := by
  have fifo : (issue s c a b).memorySys.stores c = (a,b) :: [] := by
    simp [issue, put, clean]
  exact ⟨_, Step.propagate _ rfl fifo, by simp [issue, put, Ne.symm different]⟩

/-- Delivery can split a normal store from propagation, including on UP.
The handler forwards from the interrupted CPU's FIFO. An independent
CPU with an empty FIFO can still observe the pre-interrupt RAM byte. -/
theorem tso_handler_forward (ports : Interrupt.Ports (platform P .x86Tso))
    (s : State (Interrupt.platform P) .x86Tso) (c d v : Nat) (x : PhysAddr) (b : UInt8)
    (normal : s.irq.inService c = []) (ready : Interrupt.Deliverable ports s c d v) :
    ∃ t : State (Interrupt.platform P) .x86Tso,
      Interrupt.Step ports (issue s c x b) (.vis (.irqDeliver c v)) t ∧
      t.irq.inService c = [v] ∧
      Step _ .x86Tso t (.vis (.memRead c .normal x 1 b.toUInt64 .none)) t ∧
      ∀ j, j < ports.cpuCount → j ≠ c → s.memorySys.stores j = [] →
        Step _ .x86Tso t (.vis (.memRead j .normal x 1 (s.memory x).toUInt64 .none)) t := by
  let u := issue s c x b
  have enabled : Interrupt.Deliverable ports u c d v := ready
  let t : State (Interrupt.platform P) .x86Tso := Interrupt.deliver ports u c d v
  refine ⟨t, Interrupt.Step.deliverIRQ enabled, ?_, ?_, ?_⟩
  · simp [t, Interrupt.deliver, Interrupt.switch, u, issue, normal]
  · have localRead : read t c x = b := (tso_forward s c x b).1
    rw [← localRead]
    exact Step.load (dom := .normal) (o := .none) t trivial trivial x
  · intro j _ other emptyFIFO
    have remote : read t j x = s.memory x := by
      change read u j x = _
      rw [tso_other s c j x b other]
      simp [read, emptyFIFO]
    rw [← remote]
    exact Step.load (dom := .normal) (o := .none) t trivial trivial x

/-- A conservative per-CPU trace check. A later write invalidates an
earlier fence, even when the write came from an interrupt handler.
CPU fences alone never establish outbound device visibility. -/
def outstanding (m : MemoryModel) (x : PhysAddr) (pending : List CpuId) :
    Label → List CpuId
  | .vis (.memWrite c _ a 1 _ o) =>
    if m = .x86Tso ∧ o = .seqCst then pending.filter (· != c)
    else if x = a ∧ (m = .device ∨ m = .x86Tso) then pending.insert c else pending
  | .vis (.atomicRMW c a 1 _ _ _) =>
    if m = .x86Tso then pending.filter (· != c)
    else if x = a ∧ m = .device then pending.insert c else pending
  | .vis (.fence c o) =>
    match o with
    | .dmaWmb => pending.filter (· != c)
    | .smpMb | .hwFence | .mfence | .seqCst =>
      if m = .device then pending else pending.filter (· != c)
    | _ => pending
  | _ => pending

/-- Only meaningful for a trace of the byte semantics. Silent propagation
can empty a queue before the next fence, so failure is inconclusive. -/
def checkDrained (m : MemoryModel) (x : PhysAddr) (tr : Trace) : Bool :=
  (tr.foldl (outstanding m x) []).isEmpty

/-- A handler can invalidate a preceding DMA barrier. A barrier on
another CPU, a CPU fence or register readback cannot republish its store. -/
theorem handler_publication (c j : CpuId) (d : DeviceId) (v : Nat)
    (x reg : PhysAddr) (b r : UInt64) (other : j ≠ c) :
    let tr : Trace := [.vis (.fence c .dmaWmb), .vis (.irqRaise d v),
      .vis (.irqDeliver c v), .vis (.memWrite c .normal x 1 b .none), .vis (.irqReturn c v),
      .vis (.fence j .dmaWmb), .vis (.fence c .mfence), .vis (.mmioRead c d reg 1 r)]
    checkDrained .device x tr = false ∧
      checkDrained .device x (tr ++ [.vis (.fence c .dmaWmb)]) = true := by
  simp [checkDrained, outstanding, List.insert, Ne.symm other]

/-- The device publication queue can only grow in the device profile. -/
def QueueBound (m : MemoryModel) (q : Queues) (j : CpuId) (x : PhysAddr) (pending : List CpuId) :
    Prop :=
  (j ∉ pending → ∀ b, (x,b) ∉ q.stores j) ∧
    (j ∉ pending ∨ m ≠ .device → x ∉ q.dirty j)

private theorem bound_commit {j c : CpuId} {x y : PhysAddr} {b : UInt8} {p : List CpuId}
    (h : QueueBound m s.memorySys j x p) :
    QueueBound m (commit s c y b).memorySys j x (if x = y ∧ m = .device then p.insert c else p) := by
  by_cases dev : m = .device
  · subst m
    by_cases hj : j = c <;> by_cases hx : x = y <;>
      simp [QueueBound, commit, put, hj, hx] at h ⊢ <;> grind
  · simpa [QueueBound, commit, dev] using h

private theorem tso_commit {s : State P .x86Tso} {j c : CpuId} {x y : PhysAddr}
    {b : UInt8} {p : List CpuId} (h : QueueBound .x86Tso s.memorySys j x p)
    (drain : s.memorySys.stores c = []) :
    QueueBound .x86Tso (commit s c y b).memorySys j x (p.filter (· != c)) := by
  simp [QueueBound, commit] at h ⊢
  grind

theorem outstanding_step {l : Label} (hs : Step P m s l t)
    {j : CpuId} {x : PhysAddr} {p : List CpuId} (h : QueueBound m s.memorySys j x p) :
    QueueBound m t.memorySys j x (outstanding m x p l) := by
  cases hs with
  | load | mmioRead | postWrite | complete => exact h
  | @rmw c _ _ _ _ y b drain =>
    by_cases tso : m = .x86Tso
    · subst m
      simpa [outstanding] using tso_commit (y := y) (b := b) h drain
    · simpa [outstanding, tso] using bound_commit (c := c) (y := y) (b := b) h
  | @store c _ _ _ _ _ y b drain =>
    split
    · rename_i sc
      by_cases tso : m = .x86Tso
      · subst m
        simpa [outstanding, sc] using tso_commit (y := y) (b := b) h (drain sc)
      · simpa [outstanding, tso] using bound_commit (c := c) (y := y) (b := b) h
    · rename_i weak
      unfold issue
      split
      · rename_i tso
        subst m
        by_cases hj : j = c <;> by_cases hx : x = y <;>
          simp [QueueBound, outstanding, weak, hx, put, hj] at h ⊢ <;> grind
      · rename_i notTso
        simpa [outstanding, notTso] using bound_commit (c := c) (y := y) (b := b) h
  | @propagate c y b tail _ _ fifo =>
    refine ⟨?_, h.2⟩
    intro clear z hz
    apply h.1 clear z
    by_cases hj : j = c
    · subst j
      rw [fifo]
      exact List.mem_cons_of_mem _ (by simpa [put] using hz)
    · simpa [put, hj] using hz
  | @publish c pre y post _ _ dirty =>
    refine ⟨h.1, ?_⟩
    intro clear hx
    apply h.2 clear
    by_cases hj : j = c
    · subst j
      rw [dirty]
      simp [put] at hx ⊢
      grind
    · simpa [put, hj] using hx
  | @fence c o _ _ ready =>
    by_cases dev : m = .device <;> cases o <;>
      simp [fenceReady, outstanding, QueueBound, dev] at ready h ⊢ <;> grind

/-- Other subsystems may change RAM but cannot manufacture a successful
CPU memory event or insert unlabelled stores into the two queues. -/
def QueueFrame (M : MachineSemantics (platform P m)) : Prop :=
  ∀ s l t, M.step s l t → Step P m s l t ∨
    (t.memorySys.stores = s.memorySys.stores ∧ t.memorySys.dirty = s.memorySys.dirty ∧
      ∀ e, l = .vis e → e.category ≠ .cpuMem)

theorem outstanding_sound {M : MachineSemantics (platform P m)}
    (frame : QueueFrame (P := P) (m := m) M) {tr : Trace} (steps : Steps M s tr t)
    (clean : DrainedAt s.memorySys a)
    (checked : checkDrained m a tr = true) :
    DrainedAt t.memorySys a := by
  intro j
  have aux (p : List CpuId) (h : QueueBound m s.memorySys j a p) :
      QueueBound m t.memorySys j a (tr.foldl (outstanding m a) p) := by
    clear checked clean
    induction steps generalizing p with
    | refl => exact h
    | @step u v _ l _ hs _ ih =>
      apply ih
      rcases frame u l v hs with mem | ⟨stores, dirty, other⟩
      · exact outstanding_step mem h
      have keep : j ∉ outstanding m a p l → j ∉ p := by
        cases l with
        | tau => exact id
        | vis e =>
          have ne := other e rfl
          cases e <;> first | exact id | exact (ne rfl).elim
      exact ⟨fun hp => stores.symm ▸ h.1 (keep hp),
        fun hp => dirty.symm ▸ h.2 (hp.imp_left keep)⟩
  have bound := aux [] ⟨fun _ => (clean j).1, fun _ => (clean j).2⟩
  simp [checkDrained] at checked
  rw [checked] at bound
  exact ⟨bound.1 (by simp), bound.2 (.inl (by simp))⟩

theorem irq_frame {l : Label} (hs : Step P m s l t) : t.irq = s.irq := by
  cases hs <;> try rfl
  split
  · rfl
  · unfold issue
    split <;> rfl


/-- The completion label carries no physical address. Keep the submitted
transfer until completion, even if its translation has since changed. -/
inductive TransferStep : List Transfer → Label → List Transfer → Prop where
  | submit (tx : Transfer) : TransferStep xs (.vis (DMA.transferEvent tx)) (tx :: xs)
  | complete (tx : Transfer) (pending : tx ∈ xs) :
      TransferStep xs (.vis (.dmaCompletion tx.dev tx.id)) (xs.erase tx)
  | frame (other : ∀ d, DMA.submitted d l = false ∧ DMA.completed d l = false) :
      TransferStep xs l xs

/-- Projection of the concrete DMA rules, including unmap and invalidation. -/
theorem dma_projection {base : Platform} {spec : DeviceSpec}
    {u w : DMA.State base spec} {l : Label} (h : DMA.Step base spec u l w) :
    TransferStep u.iommu.outstanding l w.iommu.outstanding := by
  cases h with
  | issue _ _ _ _ tx _ _ submit =>
    obtain ⟨_, _, _, queued, _⟩ := IommuState.submit_spec submit
    rw [show IommuState.outstanding _ = _ from queued]
    exact .submit tx
  | complete tx _ pending _ => exact .complete tx pending
  | io _ _ a _ _ _ =>
    cases a with
    | mk space _ _ _ write =>
      cases space <;> cases write <;> exact .frame (fun _ => ⟨rfl, rfl⟩)
  | _ => exact .frame (fun _ => ⟨rfl, rfl⟩)

theorem TransferStep.balance {xs ys l} (h : TransferStep xs l ys) (d : DeviceId) :
    ys.countP (fun tx => tx.dev == d) + (DMA.completed d l).toNat =
    xs.countP (fun tx => tx.dev == d) + (DMA.submitted d l).toNat := by
  cases h with
  | submit tx =>
    unfold DMA.transferEvent
    split <;> simp [List.countP_cons, DMA.submitted, DMA.completed, Bool.toNat]
  | complete tx pending =>
    have count := (List.perm_cons_erase pending).countP_eq (fun x => x.dev == d)
    rw [List.countP_cons] at count
    simpa [DMA.completed, DMA.submitted, Bool.toNat] using count.symm
  | frame other => simp [(other d).1, (other d).2]

/-- A device-wide wait is stronger than draining one byte. Neither a CPU
fence nor an IRQ nor a completion on a different device counts as a wait. -/
def checkDmaDrained (d : DeviceId) (tr : Trace) : Bool :=
  tr.countP (DMA.submitted d) == tr.countP (DMA.completed d)

def TransferFrame {Q : Platform} (M : MachineSemantics Q)
    (pending : MachineState Q → List Transfer) : Prop :=
  ∀ s l t, M.step s l t → TransferStep (pending s) l (pending t)

theorem checkDmaDrained_sound {Q : Platform} {M : MachineSemantics Q}
    {pending : MachineState Q → List Transfer} (frame : TransferFrame M pending)
    {u w tr} (run : Steps M u tr w) {d : DeviceId}
    (empty : ∀ tx ∈ pending u, tx.dev ≠ d) (ok : checkDmaDrained d tr = true) :
    ∀ tx ∈ pending w, tx.dev ≠ d := by
  let count := fun x => (pending x).countP (fun tx => tx.dev == d)
  have total : count w + tr.countP (DMA.completed d) = count u + tr.countP (DMA.submitted d) := by
    clear empty ok
    induction run with
    | refl => rfl
    | @step a b _ l _ h _ ih =>
      have eq := (frame a l b h).balance d
      unfold count at *
      simp [List.countP_cons, Bool.toNat] at eq ⊢
      omega
  have zero : count u = 0 := by simpa [count, List.countP_eq_zero] using empty
  rw [zero, show tr.countP (DMA.submitted d) = _ from beq_iff_eq.mp ok] at total
  have last : count w = 0 := by omega
  simpa [count, List.countP_eq_zero] using last

end Solver.Machine.Memory
