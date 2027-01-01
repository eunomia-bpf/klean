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

/-- Returning to normal execution can restore the service stack while
leaving a posted write behind, even immediately after a valid readback.
The delivery and memory rules operate on the very same machine state. -/
theorem interrupted_readback (ports : Interrupt.Ports (platform P .device))
    (u : State (Interrupt.platform P) .device) (c src v d : Nat) (reg dst : PhysAddr)
    (r b : UInt8) (normal : u.irq.inService c = [])
    (ready : Interrupt.Deliverable ports u c src v)
    (emptyQ : u.memorySys.posted d = []) (flush : u.memorySys.readback d reg = true) :
    let M : MachineSemantics (platform (Interrupt.platform P) .device) :=
      ⟨fun x l y => Step _ .device x l y ∨ Interrupt.Step ports x l y⟩
    ∃ w, Steps M u [.vis (.mmioRead c d reg 1 r.toUInt64), .vis (.irqDeliver c v),
        .vis (.mmioWrite c d dst 1 b.toUInt64), .vis (.irqReturn c v)] w ∧
      w.irq.inService c = [] ∧ w.memorySys.posted d = [(dst,b)] ∧
      ∀ z, ¬ M.step w (.vis (.mmioRead c d reg 1 r.toUInt64)) z := by
  intro M
  let h : State (Interrupt.platform P) .device := Interrupt.deliver ports u c src v
  let k : State (Interrupt.platform P) .device := { h with memorySys :=
    { h.memorySys with posted := put h.memorySys.posted d (h.memorySys.posted d ++ [(dst,b)]) } }
  have entry : Interrupt.Step ports u (.vis (.irqDeliver c v)) h := .deliverIRQ ready
  obtain ⟨w, ret, stack, _, queues, _⟩ := Interrupt.resume_after (P := platform P .device) (u := k) entry rfl
  have pending : w.memorySys.posted d = [(dst,b)] := by
    simp [queues, k, h, Interrupt.deliver, Interrupt.switch, put, emptyQ]
  refine ⟨w, .step (.inl (Step.mmioRead u rfl trivial d reg r (fun _ => emptyQ)))
    (.step (.inr entry) (.step (.inl (Step.postWrite h rfl trivial d dst b))
      (.single (.inr ret)))), stack.trans normal, pending, ?_⟩
  intro z bad
  rcases bad with readStep | irq
  · have clean := readback_drained (P := Interrupt.platform P) readStep (by rw [queues]; exact flush)
    simp [pending] at clean
  · have impossible {x y : MachineState (Interrupt.platform (platform P .device))}
        (hs : Interrupt.Step ports x (.vis (.mmioRead c d reg 1 r.toUInt64)) y) : False := by
      cases hs
    exact impossible irq

namespace Posted

inductive Effect where
  | write
  | readback
  deriving DecidableEq

/-- Port outputs carry no device identifier. Conservatively invalidate
all devices. A read must match both device and designated register. -/
def project (dev : DeviceId) (reg : PhysAddr) : Label → Option Effect
  | .vis (.mmioWrite _ d _ _ _) => if d = dev then some .write else none
  | .vis (.portOut ..) => some .write
  | .vis (.mmioRead _ d a _ _) => if d = dev ∧ a = reg then some .readback else none
  | _ => none

/-- Start with unknown queue contents. Silent completions are allowed
but cannot serve as evidence of an empty queue. -/
def check (xs : List Effect) : Bool := xs.getLast? == some .readback

def Preserves (before after : Prop) : Option Effect → Prop
  | none => before → after
  | some .write => True
  | some .readback => after

def Frame {Q : Platform} (M : MachineSemantics Q) (emptyQ : MachineState Q → Prop)
    (dev : DeviceId) (reg : PhysAddr) : Prop :=
  ∀ u l w, M.step u l w → Preserves (emptyQ u) (emptyQ w) (project dev reg l)

theorem check_sound {Q : Platform} {M : MachineSemantics Q} {emptyQ : MachineState Q → Prop}
    {dev reg} (frame : Frame M emptyQ dev reg) {u w tr} (run : Steps M u tr w)
    (checked : check (tr.filterMap (project dev reg)) = true) : emptyQ w := by
  have aux (initial : Option Effect) (safe : initial = some .readback → emptyQ u)
      (last : ((tr.filterMap (project dev reg)).getLast?.or initial) = some .readback) :
      emptyQ w := by
    clear checked
    induction run generalizing initial with
    | refl => exact safe last
    | @step x y z l trace hs _ ih =>
      have h := frame x l y hs
      cases he : project dev reg l with
      | none =>
        rw [he] at h
        exact ih initial (fun ok => h (safe ok)) (by simpa [he] using last)
      | some e =>
        apply ih (some e)
        · intro eq
          rw [he, eq] at h
          exact h
        · rw [List.filterMap_cons, he] at last
          cases ht : trace.filterMap (project dev reg) <;> simp [ht] at last ⊢
          all_goals rw [last] <;> rfl
  exact aux none (by simp) (by simpa [check] using checked)

theorem memory_step {dev reg l} (h : Step P m s l t)
    (flush : s.memorySys.readback dev reg = true) :
    Preserves (s.memorySys.posted dev = []) (t.memorySys.posted dev = []) (project dev reg l) := by
  cases h with
  | @postWrite _ _ _ _ d _ _ =>
    by_cases eq : d = dev <;> simp [project, Preserves, put, eq, Ne.symm]
  | @complete d _ _ _ _ fifo =>
    by_cases eq : d = dev
    · subst d
      simp [project, Preserves, fifo]
    · simp [project, Preserves, put, Ne.symm eq]
  | mmioRead _ _ _ d a _ drain =>
    by_cases eq : d = dev ∧ a = reg
    · obtain ⟨rfl, rfl⟩ := eq
      exact by simpa [project, Preserves] using drain flush
    · simp [project, Preserves, eq]
  | store => cases m <;> split <;> exact id
  | rmw => cases m <;> exact id
  | _ => exact id

private theorem issue_read {d : DeviceSpec} {x y : d.State} {q q' : Bus.Queue}
    {a : Bus.Access} (read : a.write = false)
    (h : Bus.issue d x q a = some (y, q')) : q' = [] := by
  unfold Bus.issue at h
  cases he : d.addressMap.find? (fun r =>
      r.address == a.addr && r.space == a.space && r.width == a.width) with
  | none => simp [he] at h
  | some r =>
    simp [he, read, guard, failure] at h
    split at h <;> simp_all
    split at h <;> simp_all
    cases hr : d.read x r a.value <;> simp [hr] at h
    exact h.2

/-- The bus implementation validates reads and waits for that device's
FIFO. Port writes, including posted ones, cannot bypass the projection. -/
theorem dma_frame {base : Platform} {spec : DeviceSpec} (dev : DeviceId) (reg : PhysAddr) :
    Frame (DMA.machine base spec) (fun u => u.bus dev = []) dev reg := by
  intro u l w step
  cases step with
  | io c d a next q issued =>
    by_cases same : d = dev
    · subst d
      cases hw : a.write
      · have drained := issue_read hw issued
        cases a with
        | mk space addr width value write =>
          change write = _ at hw
          cases space <;> simp [Bus.Access.event, hw, project, DMA.update, drained, Preserves]
          split <;> simp
      · cases a with
        | mk space addr width value write =>
          change write = _ at hw
          cases space <;> simp [Bus.Access.event, hw, project, Preserves]
    · cases a with
      | mk space addr width value write =>
        cases space <;> cases write <;>
          simp [Bus.Access.event, project, Preserves, DMA.update, Ne.symm same, same]
  | flush d next q flushed =>
    by_cases same : d = dev
    · subst d
      intro empty
      simp [Bus.flush, empty] at flushed
    · simp [project, Preserves, DMA.update, Ne.symm same]
  | issue _ _ _ _ tx _ _ _ =>
    unfold DMA.transferEvent
    split <;> exact id
  | _ => exact id

end Posted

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

end Solver.Machine.Memory
