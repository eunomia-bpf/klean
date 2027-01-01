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
  -- Coherent inbound writes commit to RAM at completion. Read ordering
  -- imposes no outbound drain and cannot flush a CPU store buffer.
  | .dmaRmb | .compilerBarrier | .acquire | .release | .acqRel => True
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

/-- CPU memory events cannot change the service stack or emit controller labels. -/
theorem controller_frame {l : Label} (hs : Step P m s l t) :
    t.irq = s.irq ∧ ∀ cpu stack, Interrupt.track cpu stack l = some stack := by
  constructor
  · cases hs <;> try rfl
    split
    · rfl
    · unfold issue
      split <;> rfl
  · cases hs <;> intros <;> rfl

namespace Publication

/-- One physical byte and the register that announces it. A separate
projection can be used for each byte of a descriptor. -/
structure Target where
  cpu : CpuId
  byte : PhysAddr
  value : UInt64
  dev : DeviceId
  reg : PhysAddr

inductive Action where
  | write | barrier | notify | conflict
  deriving DecidableEq

inductive Phase where
  | initial | pending | ready | sent | rejected
  deriving DecidableEq

/-- A new write can start another publication after notification.
Each round needs its own write and barrier. Rejection is permanent. -/
def advance : Phase → Action → Phase
  | .rejected, _ => .rejected
  | _, .write => .pending
  | .pending, .barrier => .ready
  | phase, .barrier => phase
  | .ready, .notify => .sent
  | _, _ => .rejected

def check (script : List Action) : Bool :=
  decide (script.foldl advance .initial = .sent)

/-- No later action can repair an out-of-order notification. This
also checks notifications in prefixes of nonterminating executions. -/
theorem notify_prefix {xs pre rest : List Action}
    (safe : xs.foldl advance .initial ≠ .rejected)
    (splitAt : xs = pre ++ .notify :: rest) : check (pre ++ [.notify]) = true := by
  have sticky (ys : List Action) : ys.foldl advance .rejected = .rejected := by
    induction ys with
    | nil => rfl
    | cons a _ ih => cases a <;> exact ih
  rw [splitAt, List.foldl_append, List.foldl_cons] at safe
  simp only [check, List.foldl_append, List.foldl_cons, List.foldl_nil, decide_eq_true_eq]
  cases h : pre.foldl advance .initial <;> simp [h, advance, sticky] at safe ⊢

/-- The byte semantics has unit-width CPU writes. Other transitions must
frame the byte, including DMA completions with silent labels. -/
def project (k : Target) : Label → Option Action
  | .vis (.memWrite c _ a 1 b _) =>
    if a ≠ k.byte then none else
      some (if c = k.cpu ∧ b = k.value then .write else .conflict)
  | .vis (.atomicRMW _ a 1 _ _ _) => if a = k.byte then some .conflict else none
  | .vis (.fence c .dmaWmb) => if c = k.cpu then some .barrier else none
  | .vis (.mmioWrite c d a _ _) =>
    if d = k.dev ∧ a = k.reg then some (if c = k.cpu then .notify else .conflict) else none
  | _ => none

variable {k : Target} {u w : State P .device} {ph : Phase} {l : Label}

def Visible (k : Target) (u : State P .device) : Prop :=
  (u.memory k.byte).toUInt64 = k.value ∧ dmaView u k.byte = u.memory k.byte

def Inv (k : Target) (u : State P .device) : Phase → Prop
  | .pending => (u.memory k.byte).toUInt64 = k.value ∧
      (k.byte ∈ u.memorySys.dirty k.cpu ∨ dmaView u k.byte = u.memory k.byte)
  | .ready => Visible k u
  | _ => True

def update (k : Target) (ph : Phase) (l : Label) : Phase :=
  ((project k l).map (advance ph)).getD ph

theorem memory_step (hs : Step P .device u l w) (h : Inv k u ph) :
    Inv k w (update k ph l) := by
  cases hs with
  | load | mmioRead | complete => exact h
  | propagate _ impossible => contradiction
  | @store c _ _ _ _ _ x b _ =>
    have store : ∀ (s : State P .device) o,
        (if o = MemOrder.seqCst then commit s c x b else issue s c x b) = commit s c x b := by
      simp [issue]
    rw [store]
    by_cases eq : x = k.byte
    · subst x
      by_cases hit : c = k.cpu ∧ b.toUInt64 = k.value
      · cases ph <;> simp [update, project, advance, Inv, commit, put, hit.1, hit.2]
      · cases ph <;> simp [update, project, hit, advance, Inv]
    · cases ph <;> simp [update, project, eq, Inv, Visible, commit, dmaView, put, Ne.symm eq] at h ⊢
      all_goals grind
  | @rmw c _ _ _ _ x b _ =>
    by_cases eq : x = k.byte
    · cases ph <;> simp [update, project, eq, advance, Inv]
    · cases ph <;> simp [update, project, eq, Inv, Visible, commit, dmaView, put, Ne.symm eq] at h ⊢
      all_goals grind
  | @publish c pre x post _ _ dirty =>
    change Inv k _ ph
    cases ph <;> simp [Inv, Visible, dmaView, put] at h ⊢
    all_goals by_cases hc : k.cpu = c <;> simp [hc, dirty] at * <;> grind
  | @fence c o _ _ ready =>
    cases o <;> try exact h
    by_cases eq : c = k.cpu
    · subst c
      cases ph <;> simp [update, project, advance, Inv, Visible, fenceReady] at h ready ⊢
      all_goals grind
    · simpa [update, project, eq] using h
  | @postWrite c _ _ _ d x _ =>
    by_cases hit : d = k.dev ∧ x = k.reg
    · by_cases origin : c = k.cpu <;> cases ph <;> simp [update, project, hit, origin, advance, Inv]
    · simpa [update, project, hit, Inv, Visible, dmaView] using h

/-- Project the queue and RAM effects of a CPU instruction independently
of its control update. Other transitions may change unrelated storage.
The implementation must account for silent device effects on this byte. -/
def Frame (ports : Interrupt.Ports (platform P .device))
    (M : MachineSemantics (platform (Interrupt.platform P) .device)) (target : Target) : Prop :=
  ∀ s e t, M.step s e t →
    (∃ out, Step (Interrupt.platform P) .device s e out ∧
      t.irq.inService = out.irq.inService ∧ t.memory = out.memory ∧ t.memorySys = out.memorySys) ∨
    Interrupt.Step ports s e t ∨
    (t.irq.inService = s.irq.inService ∧
      (∀ cpu stack, Interrupt.track cpu stack e = some stack) ∧
      project target e = none ∧ t.memory target.byte = s.memory target.byte ∧
      t.memorySys.visible target.byte = s.memorySys.visible target.byte ∧
      t.memorySys.dirty target.cpu = s.memorySys.dirty target.cpu)

variable {ports : Interrupt.Ports (platform P .device)}
  {M : MachineSemantics (platform (Interrupt.platform P) .device)}
  {s₀ s₁ : State (Interrupt.platform P) .device} {tr : Trace}

private theorem interrupt_skip {p : Interrupt.Ports P} {x y}
    (step : Interrupt.Step p x l y) : project k l = none := by
  cases step <;> rfl

theorem replay (frame : Frame ports M k) (run : Steps M s₀ tr s₁) (h : Inv k s₀ ph) :
    Inv k s₁ ((tr.filterMap (project k)).foldl advance ph) := by
  induction run generalizing ph with
  | refl => exact h
  | @step s t _ e rest hs _ ih =>
    have next : Inv k t (update k ph e) := by
      rcases frame s e t hs with mem | irq | ⟨_, _, skip, ram, view, queue⟩
      · obtain ⟨out, step, _, ram, q⟩ := mem
        have result := memory_step step h
        cases eq : update k ph e <;>
          simp [eq, Inv, Visible, dmaView, ram, q] at result ⊢ <;> exact result
      · obtain ⟨ram, q⟩ := Interrupt.memory_frame irq
        have skip := interrupt_skip (k := k) irq
        cases ph <;> simp [Inv, Visible, dmaView, update, skip, ram, q] at h ⊢ <;> exact h
      · cases ph <;> simp [Inv, Visible, dmaView, update, skip, ram, view, queue] at h ⊢ <;> exact h
    specialize ih next
    cases eq : project k e <;> simpa [List.filterMap_cons, update, eq] using ih

theorem Frame.stacks (frame : Frame ports M k) :
    Interrupt.StackFrame ports M := by
  intro s e t hs
  rcases frame s e t hs with mem | irq | other
  · obtain ⟨_, step, stacks, _⟩ := mem
    obtain ⟨same, skip⟩ := controller_frame step
    exact .inr ⟨by rw [stacks, same], skip⟩
  · exact .inl irq
  · exact .inr ⟨other.1, other.2.1⟩

/-- Evaluate the prefix immediately before the matching doorbell. The
notification is checked separately so no later fence can repair its order. -/
theorem check_sound (frame : Frame ports M k) (run : Steps M s₀ tr s₁)
    {script : List Action} (checked : check script = true)
    (binding : tr.filterMap (project k) ++ [.notify] = script)
    (balanced : tr.foldlM (Interrupt.track k.cpu) [] = some []) :
    Visible k s₁ ∧ s₁.irq.inService k.cpu = s₀.irq.inService k.cpu := by
  constructor
  · have h := replay (ph := .initial) frame run trivial
    rw [← binding] at checked
    simp only [check, List.foldl_append, List.foldl_cons, List.foldl_nil,
      decide_eq_true_eq] at checked
    cases eq : (tr.filterMap (project k)).foldl advance .initial <;>
      simp [eq, advance] at checked h
    exact h
  · exact Interrupt.balanced_interval ports frame.stacks run _ balanced

/-- A posted doorbell leaves both observations intact. If no further
projected effect intervenes, visibility still holds at the fetch. -/
theorem until_fetch (frame : Frame ports M k)
    {posted b} (ring : M.step s₀ (.vis (.mmioWrite k.cpu k.dev k.reg 1 b)) posted)
    (run : Steps M posted tr s₁) (quiet : tr.filterMap (project k) = [])
    (visible : Visible k s₀) : Visible k s₁ := by
  have postedVisible : Visible k posted := by
    rcases frame _ _ _ ring with mem | irq | other
    · obtain ⟨out, step, _, ram, q⟩ := mem
      cases step
      simpa [Visible, dmaView, ram, q] using visible
    · exact False.elim (by simpa [project] using interrupt_skip (k := k) irq)
    · have skip := other.2.2.1
      simp [project] at skip
  have h := replay (ph := .ready) frame run postedVisible
  rw [quiet] at h
  exact h

end Publication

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

namespace Handoff

/-- A call with no fence contract may issue arbitrary writes. A fence
retains its original ordering tag even if it has no draining effect. -/
inductive Action where
  | write
  | fence (order : MemOrder)
  | readback
  deriving DecidableEq

def update (m : MemoryModel) (dirty : Bool) : Action → Bool
  | .write => true
  | .fence .dmaWmb => false
  | .fence .smpMb | .fence .hwFence | .fence .mfence | .fence .seqCst =>
    if m = .device then dirty else false
  | .fence _ | .readback => dirty

/-- The bus queue is shared across CPUs. Even a full CPU drain leaves
this obligation unchanged. Only an addressed readback discharges it. -/
def postedUpdate (dirty : Bool) : Action → Bool
  | .write => true
  | .fence _ => dirty
  | .readback => false

def busAction : Posted.Effect → Action
  | .write => .write
  | .readback => .readback

theorem posted_check {xs : List Posted.Effect}
    (clean : (xs.map busAction).foldl postedUpdate true = false) :
    Posted.check xs = true := by
  have aux {ys : List Posted.Effect} (dirty : Bool) (ne : ys ≠ [])
      (h : (ys.map busAction).foldl postedUpdate dirty = false) : Posted.check ys = true := by
    induction ys generalizing dirty with
    | nil => contradiction
    | cons y ys ih =>
      cases ys with
      | nil => cases y <;> simp [Posted.check, busAction, postedUpdate] at h ⊢
      | cons z zs => exact ih _ (by simp) h
  exact aux true (by rintro rfl; contradiction) clean

/-- Keep all stores and RMWs conservatively, including strong updates.
The same FIFO serves normal execution and every level of preemption. -/
def project (c : CpuId) : Label → Option Action
  | .vis (.memWrite j ..) | .vis (.atomicRMW j ..) =>
    if j = c then some .write else none
  | .vis (.fence j o) => if j = c then some (.fence o) else none
  | _ => none

private theorem update_sound {c : CpuId} {p : List CpuId} {dirty : Bool} {l : Label}
    (h : c ∈ p → dirty = true) :
    c ∈ outstanding m a p l →
      ((project c l).map (update m dirty)).getD dirty = true := by
  cases l with
  | tau => exact h
  | vis e =>
    cases e <;> try exact h
    case fence j o =>
      cases o <;> by_cases eq : j = c <;> by_cases dev : m = .device <;>
        simp [outstanding, project, eq, dev, update] <;> grind
    case memWrite j _ _ w _ _ =>
      by_cases eq : j = c
      · simp [project, eq, update]
      simp [project, eq]
      unfold outstanding
      split <;> grind
    case atomicRMW j _ w _ _ _ =>
      by_cases eq : j = c
      · simp [project, eq, update]
      simp [project, eq]
      unfold outstanding
      split <;> grind

theorem local_drain {tr : Trace} {c : CpuId} {p : List CpuId} {dirty : Bool}
    (initial : c ∈ p → dirty = true)
    (clean : (tr.filterMap (project c)).foldl (update m) dirty = false) :
    c ∉ tr.foldl (outstanding m a) p := by
  induction tr generalizing dirty p with
  | nil => simp_all
  | cons l tr ih =>
    apply ih (update_sound (l := l) initial)
    cases he : project c l <;> simpa [he] using clean

/-- Handoffs on different CPUs may interleave arbitrarily. -/
theorem all_drained {tr : Trace}
    (clean : ∀ c, (tr.filterMap (project c)).foldl (update m) false = false) :
    tr.foldl (outstanding m a) [] = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun c => local_drain (by simp) (clean c)

end Handoff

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

/-- The instruction may also advance its language continuation. -/
def QueueProjection (M : MachineSemantics (platform P m)) : Prop :=
  ∀ s l t, M.step s l t →
    (∃ u, Step P m s l u ∧ t.memorySys = u.memorySys) ∨
    (t.memorySys.stores = s.memorySys.stores ∧ t.memorySys.dirty = s.memorySys.dirty ∧
      ∀ e, l = .vis e → e.category ≠ .cpuMem)

theorem projected_bound {M : MachineSemantics (platform P m)}
    (frame : QueueProjection (P := P) (m := m) M) {tr : Trace} (steps : Steps M s tr t)
    {j : CpuId} {p : List CpuId} (h : QueueBound m s.memorySys j a p) :
    QueueBound m t.memorySys j a (tr.foldl (outstanding m a) p) := by
  induction steps generalizing p with
  | refl => exact h
  | @step u v _ l _ hs _ ih =>
    apply ih
    rcases frame u l v hs with ⟨_, mem, same⟩ | ⟨stores, dirty, other⟩
    · rw [same]
      exact outstanding_step mem h
    have keep : j ∉ outstanding m a p l → j ∉ p := by
      cases l with
      | tau => exact id
      | vis e =>
        have ne := other e rfl
        cases e <;> first | exact id | exact (ne rfl).elim
    exact ⟨fun hp => stores.symm ▸ h.1 (keep hp),
      fun hp => dirty.symm ▸ h.2 (hp.imp_left keep)⟩

theorem queue_bound {M : MachineSemantics (platform P m)}
    (frame : QueueFrame (P := P) (m := m) M) {tr : Trace} (steps : Steps M s tr t)
    {j : CpuId} {p : List CpuId} (h : QueueBound m s.memorySys j a p) :
    QueueBound m t.memorySys j a (tr.foldl (outstanding m a) p) := by
  apply projected_bound _ steps h
  intro x l y hs
  exact (frame x l y hs).imp_left fun step => ⟨y, step, rfl⟩

/-- A completed handoff clears even preexisting stores on this CPU.
Other CPUs need independent evidence. Inactive device queues must start clear. -/
theorem Handoff.return_drained {M : MachineSemantics (platform P m)}
    (frame : QueueFrame (P := P) (m := m) M) {tr : Trace} (steps : Steps M s tr t)
    {c : CpuId} (clean : (tr.filterMap (project c)).foldl (update m) true = false)
    (inactive : m ≠ .device → a ∉ s.memorySys.dirty c) :
    (∀ b, (a,b) ∉ t.memorySys.stores c) ∧ a ∉ t.memorySys.dirty c := by
  have h : QueueBound m s.memorySys c a [c] :=
    ⟨by simp, by simpa using inactive⟩
  have bound := queue_bound frame steps h
  have done := local_drain (a := a) (p := [c]) (fun _ => rfl) clean
  exact ⟨bound.1 done, bound.2 (.inl done)⟩

theorem projected_drain {M : MachineSemantics (platform P m)}
    (frame : QueueProjection (P := P) (m := m) M) {tr : Trace} (steps : Steps M s tr t)
    (clean : DrainedAt s.memorySys a)
    (checked : checkDrained m a tr = true) :
    DrainedAt t.memorySys a := by
  intro j
  have bound := projected_bound frame steps (j := j) (a := a) (p := [])
    ⟨fun _ => (clean j).1, fun _ => (clean j).2⟩
  simp [checkDrained] at checked
  rw [checked] at bound
  exact ⟨bound.1 (by simp), bound.2 (.inl (by simp))⟩

theorem outstanding_sound {M : MachineSemantics (platform P m)}
    (frame : QueueFrame (P := P) (m := m) M) {tr : Trace} (steps : Steps M s tr t)
    (clean : DrainedAt s.memorySys a)
    (checked : checkDrained m a tr = true) :
    DrainedAt t.memorySys a := by
  apply projected_drain _ steps clean checked
  intro a l b hs
  exact (frame a l b hs).imp_left fun step => ⟨b, step, rfl⟩

theorem irq_frame {l : Label} (hs : Step P m s l t) : t.irq = s.irq :=
  (controller_frame hs).1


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

/-- Device-wide projection. Submission labels omit the transaction ID.
The concrete TransferStep still checks the identity at completion. -/
inductive TransferAction where
  | submit
  | complete
  deriving DecidableEq

def transferAction (d : DeviceId) (l : Label) : Option TransferAction :=
  if DMA.submitted d l then some .submit
  else if DMA.completed d l then some .complete else none

/-- Reject an unmatched completion even if a later submission would
make the final counts agree. -/
def checkTransfers : Nat → List TransferAction → Bool
  | n, [] => n == 0
  | n, .submit :: xs => checkTransfers (n+1) xs
  | 0, .complete :: _ => false
  | n+1, .complete :: xs => checkTransfers n xs

theorem checkTransfers_sound {d : DeviceId} {tr : Trace} {xs : List TransferAction}
    (ok : checkTransfers 0 xs = true) (binding : tr.filterMap (transferAction d) = xs) :
    checkDmaDrained d tr = true := by
  have balance (n : Nat) (ys : List TransferAction) (h : checkTransfers n ys = true) :
      n + ys.countP (· == .submit) = ys.countP (· == .complete) := by
    induction ys generalizing n with
    | nil => simpa [checkTransfers] using h
    | cons x ys ih =>
      cases x with
      | submit =>
        have := ih (n+1) h
        simp
        omega
      | complete =>
        cases n with
        | zero => contradiction
        | succ n =>
          have := ih n h
          simp
          omega
  have eq := balance 0 xs ok
  rw [← binding, Nat.zero_add, List.countP_filterMap, List.countP_filterMap] at eq
  have sub : (fun l => ((transferAction d l).map (· == .submit)).getD false) =
      DMA.submitted d := by
    funext l
    unfold transferAction
    cases h : DMA.submitted d l <;> cases DMA.completed d l <;> rfl
  have done : (fun l => ((transferAction d l).map (· == .complete)).getD false) =
      DMA.completed d := by
    funext l
    cases l with
    | tau => rfl
    | vis e =>
      cases e <;> first | rfl | (simp [transferAction, DMA.submitted, DMA.completed]; split <;> simp_all)
  rw [sub, done] at eq
  exact beq_iff_eq.mpr eq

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
