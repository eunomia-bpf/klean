import Solver.Machine.DMA.Drain

/-!
Outbound DMA. The completion label omits both the physical address and
the data. Match a pinned read by device and transaction ID, and protect
just its byte until that ID first completes. Subsequent reuse of the ID,
the memory or the bank's data register cannot change this observation.
-/
namespace Solver.Machine.DMA.Transmit
open Solver.Core Drain

def done (x : Transfer) : Label := .vis (.dmaCompletion x.dev x.id)

/-- Stop at the first matching completion or possible conflicting write.
A DMA write can be issued long before its effect becomes visible. -/
def stop (x : Transfer) (l : Label) : Bool :=
  match l with
  | .vis (.memWrite _ _ p w ..) | .vis (.atomicRMW _ p w ..)
  | .vis (.dmaWrite _ _ p w) =>
      p.toNat ≤ x.pa.toNat && x.pa.toNat - p.toNat < w
  | _ => completion l == some (key x)

def check (pending : List Transfer) (tr : Trace) (x : Transfer) : Bool :=
  x.payload.isNone && pending.contains x &&
    pending.all (fun y => y.pa != x.pa || y.payload.isNone) &&
    tr.find? (stop x) == some (done x)

variable {base : Platform} {d : DeviceSpec} {x : Transfer} {v : UInt8}
  {s t : State base d} {l : Label}

structure Ready (x : Transfer) (v : UInt8) (s : State base d) : Prop where
  unique : Unique s.iommu.outstanding
  pending : x ∈ s.iommu.outstanding
  read : x.payload = none
  readers : ∀ y ∈ s.iommu.outstanding, y.pa = x.pa → y.payload = none
  byte : s.memory x.pa = v
  clean : s.memorySys.poison x.pa = false

private theorem Ready.erased (h : Ready x v s) :
    ∀ a ∈ s.iommu.outstanding.erase x, key a ≠ key x := by
  have count := (List.perm_cons_erase h.pending).countP_eq (fun a => key a == key x)
  have le := h.unique (key x)
  unfold multiplicity at le
  rw [count, List.countP_cons] at le
  simpa using le

/-- The label identifies one live transfer even if another device has
the same numeric ID. -/
theorem Ready.identify (h : Ready x v s) {y : Transfer}
    (mem : y ∈ s.iommu.outstanding) (eq : key y = key x) : y = x := by
  apply Decidable.byContradiction
  intro ne
  exact h.erased y ((List.mem_erase_of_ne ne).mpr mem) eq

def Progress (x : Transfer) (v : UInt8) (s : State base d) (l : Label)
    (t : State base d) : Prop :=
  (stop x l = false → Ready x v t) ∧
  (l = done x → d.transition (s.devices x.dev) (.complete x.id v) (t.devices x.dev) ∧
    x ∉ t.iommu.outstanding)

theorem step_progress (h : Ready x v s) (step : Step base d s l t) :
    Progress x v s l t := by
  have u := (step_change step).unique h.unique
  cases step with
  | issue dev id va data y io _ submit =>
    obtain ⟨_, _, _, queued, _⟩ := IommuState.submit_spec submit
    refine ⟨fun quiet => ⟨u, ?_, h.read, ?_, h.byte, h.clean⟩, ?_⟩
    · change x ∈ io.outstanding
      rw [queued]
      exact List.mem_cons_of_mem _ h.pending
    · change ∀ z ∈ io.outstanding, _
      rw [queued]
      intro z hz eq
      rcases List.mem_cons.mp hz with rfl | mem
      · cases e : z.payload with
        | none => rfl
        | some b => simp [transferEvent, e, stop, eq] at quiet
      · exact h.readers z mem eq
    · unfold transferEvent
      split <;> simp [done]
  | complete y next mem action =>
    constructor
    · intro quiet
      have ne : x ≠ y := by
        rintro rfl
        simp [stop, completion, key] at quiet
      refine ⟨u, (List.mem_erase_of_ne ne).mpr h.pending, h.read,
        fun z hz => h.readers z (List.mem_of_mem_erase hz), ?_, ?_⟩
      · change commit s.memory y x.pa = v
        by_cases eq : y.pa = x.pa
        · simp [commit, h.readers y mem eq, h.byte]
        · unfold commit
          cases y.payload <;> simp [Ne.symm eq, h.byte]
      · change completeMarks s.memorySys.poison y x.pa = false
        by_cases eq : y.pa = x.pa
        · simp [completeMarks, h.readers y mem eq, h.clean]
        · simp [completeMarks, Ne.symm eq, h.clean]
    · intro hit
      have eq : key y = key x := by simp [done] at hit; exact Prod.ext hit.1 hit.2
      have same := h.identify mem eq
      subst y
      refine ⟨?_, ?_⟩
      · simpa [update, h.byte] using action
      · change x ∉ s.iommu.outstanding.erase x
        exact fun hx => h.erased x hx rfl
  | cpuWrite c va p w a poison _ _ =>
    refine ⟨fun quiet => ⟨u, h.pending, h.read, h.readers, ?_, ?_⟩, by simp [done]⟩
    all_goals
      simp [stop] at quiet
      simp [store, writeLE, mark, h.byte, h.clean]
      omega
  | io c dev a _ _ _ =>
    cases a with
    | mk space _ _ _ write =>
      cases space <;> cases write <;>
        exact ⟨fun _ => ⟨u, h.pending, h.read, h.readers, h.byte, h.clean⟩,
          by simp [Bus.Access.event, done]⟩
  | _ => exact ⟨fun _ => ⟨u, h.pending, h.read, h.readers, h.byte, h.clean⟩, by simp [done]⟩

variable {M : MachineSemantics (platform base d)} {tr : Trace}

/-- The first matching completion is present in the trace. Its byte and
transition are fixed for every state path realizing that prefix, even
when the final state no longer records this completion. -/
def Observed (M : MachineSemantics (platform base d)) (s : State base d)
    (tr : Trace) (x : Transfer) (v : UInt8) : Prop :=
  ∃ pre rest, tr = pre ++ done x :: rest ∧ done x ∉ pre ∧
    ∀ a z, Steps M s pre a → M.step a (done x) z →
      Ready x v a ∧ d.transition (a.devices x.dev) (.complete x.id v) (z.devices x.dev) ∧
      x ∉ z.iommu.outstanding

def Projects (M : MachineSemantics (platform base d)) : Prop :=
  ∀ {x v s l t}, Ready x v s → M.step s l t → Progress x v s l t

theorem check_sound (proj : Projects M) (u : Unique s.iommu.outstanding)
    (ok : check s.iommu.outstanding tr x = true)
    (byte : s.memory x.pa = v) (clean : s.memorySys.poison x.pa = false) :
    Observed M s tr x v := by
  simp only [check, Bool.and_eq_true, Option.isNone_iff_eq_none, List.contains_iff_mem,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at ok
  obtain ⟨⟨⟨read, pending⟩, readers⟩, found⟩ := ok
  obtain ⟨_, pre, rest, eq, quiet⟩ := List.find?_eq_some_iff_append.mp found
  simp only [Bool.not_eq_true'] at quiet
  refine ⟨pre, rest, eq, ?_, ?_⟩
  · intro mem
    have := quiet _ mem
    simp [done, stop, completion, key] at this
  intro a z path last
  have init : Ready x v s :=
    ⟨u, pending, read, fun y hy e => (readers y hy).resolve_left (fun ne => ne e), byte, clean⟩
  have prior : Ready x v a := by
    clear eq last found u pending readers byte clean
    induction path with
    | refl => exact init
    | step h _ ih =>
      exact ih (fun l hl => quiet l (List.mem_cons_of_mem _ hl))
        ((proj init h).1 (quiet _ List.mem_cons_self))
  exact ⟨prior, (proj prior last).2 rfl⟩

theorem hardware {tr : Trace} (u : Unique s.iommu.outstanding)
    (ok : check s.iommu.outstanding tr x = true)
    (byte : s.memory x.pa = v) (clean : s.memorySys.poison x.pa = false) :
    Observed (machine base d) s tr x v :=
  check_sound (fun h step => step_progress h step) u ok byte clean

/-- Non-vacuity for a realized trace. Split the execution at the first
completion and recover the bank's data before any later overwrite. -/
theorem bank_data {cfg : DeviceConfig} {M : MachineSemantics (platform base cfg.spec)}
    {s t : State base cfg.spec} (obs : Observed M s tr x v) (run : Steps M s tr t) :
    ∃ pre rest a z, tr = pre ++ done x :: rest ∧ done x ∉ pre ∧
      Steps M s pre a ∧ M.step a (done x) z ∧ Steps M z rest t ∧
      Ready x v a ∧ (z.devices x.dev : Bank).lastData = v ∧ x ∉ z.iommu.outstanding := by
  obtain ⟨pre, rest, rfl, first, all⟩ := obs
  have split : ∃ a z, Steps M s pre a ∧ M.step a (done x) z ∧ Steps M z rest t := by
    clear first all
    induction pre generalizing s with
    | nil =>
      cases run with
      | step h tail => exact ⟨_, _, .refl _, h, tail⟩
    | cons l pre ih =>
      cases run with
      | step h tail =>
        obtain ⟨a, z, prev, hit, after⟩ := ih tail
        exact ⟨a, z, .step h prev, hit, after⟩
  obtain ⟨a, z, prev, hit, after⟩ := split
  obtain ⟨ready, action, gone⟩ := all a z prev hit
  exact ⟨pre, rest, a, z, rfl, first, prev, hit, after, ready, congrArg Bank.lastData action, gone⟩

/-- Validate the proposed pins against the device's current permissions
and each successive lookup. A stale cache hit takes priority over a walk. -/
def pin (d : DeviceSpec) (banks : DeviceId → d.State) (io : IommuState) :
    List Transfer → Option IommuState
  | [] => some io
  | x :: xs => do
    guard (d.dmaAllowed (banks x.dev) x.va.addr false)
    let (actual, next) ← io.submit x.dev x.id x.va none
    guard (actual == x)
    pin d banks next xs

def issues (xs : List Transfer) : Trace :=
  xs.map fun x => .vis (transferEvent x)

theorem pin_sound {xs : List Transfer} {io : IommuState}
    (ok : pin d s.devices s.iommu xs = some io) :
    Steps (machine base d) s (issues xs) {s with iommu := io} ∧
      io.outstanding = xs.reverse ++ s.iommu.outstanding ∧ ∀ x ∈ xs, x.payload = none := by
  induction xs generalizing s with
  | nil =>
    simp only [pin, Option.some.injEq] at ok
    subst io
    exact ⟨.refl _, rfl, by simp⟩
  | cons x xs ih =>
    cases sub : s.iommu.submit x.dev x.id x.va none with
    | none => simp [pin, sub, guard] at ok
    | some pair =>
      obtain ⟨actual, next⟩ := pair
      simp [pin, sub, guard] at ok
      split at ok <;> simp [failure] at ok
      rename_i permit
      split at ok <;> simp at ok
      rename_i eq
      subst actual
      obtain ⟨_, _, _, queued, _⟩ := IommuState.submit_spec sub
      obtain ⟨path, pending, reads⟩ := ih (s := {s with iommu := next}) ok
      have read : x.payload = none := by
        simp [IommuState.submit, guard, Option.bind_eq_some_iff] at sub
        grind
      exact ⟨.step (.issue _ _ _ _ _ _ _ permit sub) path,
        by simpa [queued, List.reverse_cons] using pending,
        List.forall_mem_cons.mpr ⟨read, reads⟩⟩

/-- Every permutation of the pending queue can complete at a register
bank. Each step uses the current physical byte, even after invalidation. -/
theorem bank_schedule {cfg : DeviceConfig} {s : State base cfg.spec} {order : List Transfer}
    (perm : s.iommu.outstanding.Perm order) :
    ∃ z, Steps (machine base cfg.spec) s (order.map done) z ∧ z.iommu.outstanding = [] := by
  induction order generalizing s with
  | nil => exact ⟨s, .refl _, by simpa using perm⟩
  | cons x xs ih =>
    have mem := perm.mem_iff.mpr (List.mem_cons_self (a := x))
    let bank : Bank := s.devices x.dev
    let next := { bank with completions := bank.completions + 1, lastData := s.memory x.pa }
    have step := Step.complete (base := base) (d := cfg.spec) s x next mem (by rfl)
    have tail := ((List.perm_cons_erase mem).symm.trans perm).cons_inv
    refine (show ∀ t, Step base cfg.spec s (done x) t → t.iommu.outstanding.Perm xs →
      ∃ z, Steps (machine base cfg.spec) s ((x :: xs).map done) z ∧ z.iommu.outstanding = []
      from ?_) _ step tail
    intro t h eq
    obtain ⟨z, rest, empty⟩ := ih eq
    exact ⟨z, .step h rest, empty⟩

theorem check_schedule {pending order : List Transfer} (reads : ∀ y ∈ pending, y.payload = none)
    (perm : pending.Perm order) (mem : x ∈ pending) :
    check pending (.tau :: order.map done) x = true := by
  have found (xs : List Transfer) (hx : x ∈ xs) :
      (xs.map done).find? (stop x) = some (done x) := by
    induction xs with
    | nil => contradiction
    | cons y ys ih =>
      rw [List.map_cons, List.find?_cons]
      by_cases eq : key y = key x
      · have e : done y = done x := by
          simp [key] at eq
          simp [done, eq.1, eq.2]
        rw [e, show stop x (done x) = true by simp [done, stop, completion, key]]
      · have ne : x ≠ y := fun e => eq (by rw [e])
        have next := ih ((List.mem_cons.mp hx).resolve_left ne)
        rw [show stop x (done y) = false by simpa [stop, done, completion, key] using eq]
        exact next
  have all : pending.all (fun y => y.pa != x.pa || y.payload.isNone) = true :=
    List.all_eq_true.mpr fun y hy => by simp [reads y hy]
  simp only [check, reads x mem, all, List.find?_cons, show stop x .tau = false from rfl,
    found order (perm.mem_iff.mp mem)]
  simp [mem]

end Solver.Machine.DMA.Transmit
