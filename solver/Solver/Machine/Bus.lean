import Solver.Machine.Device

namespace Solver.Machine.Bus
open Solver.Core

structure Access where
  space : Space
  addr : UInt64
  width : Nat
  value : UInt64
  write : Bool

def Access.event (a : Access) (cpu : CpuId) (dev : DeviceId) : Event :=
  match a.space, a.write with
  | .pio, false => .portIn cpu a.addr.toUInt16 a.width a.value
  | .pio, true => .portOut cpu a.addr.toUInt16 a.width a.value
  | .mmio, false => .mmioRead cpu dev a.addr a.width a.value
  | .mmio, true => .mmioWrite cpu dev a.addr a.width a.value

abbrev Queue := List (Register × UInt64)

/-- Reads are readbacks. They wait for posted writes to the device to drain.
The supplied read sample is validated by the specification. -/
def issue (d : DeviceSpec) (s : d.State) (q : Queue) (a : Access) :
    Option (d.State × Queue) := do
  let r ← d.addressMap.find? fun r =>
    r.address == a.addr && r.space == a.space && r.width == a.width
  guard (r.fits a.value)
  if a.write && r.posted then return (s, q ++ [(r, a.value)])
  guard q.isEmpty
  if a.write then return (d.write s r a.value, [])
  return (← d.read s r a.value, [])

/-- Completion of the oldest posted write is an independent bus step. -/
def flush (d : DeviceSpec) (s : d.State) : Queue → Option (d.State × Queue)
  | [] => none
  | (r, v) :: rest => some (d.write s r v, rest)

/-- Evaluate the pending FIFO in issue order. Each write sees the
result of the previous one, including write-one-to-clear masks. -/
def drain (d : DeviceSpec) (s : d.State) (q : Queue) : d.State :=
  q.foldl (fun bank x => d.write bank x.1 x.2) s

/-- A successful read requires an empty input queue and leaves it empty.
The sampled value is not constrained, so this holds for nondeterministic
registers and for arbitrary `DeviceSpec` states. -/
theorem read_queue (d : DeviceSpec) (s : d.State) (q : Queue) (a : Access)
    (t : d.State) (q' : Queue) (hread : a.write = false)
    (h : issue d s q a = some (t, q')) : q = [] ∧ q' = [] := by
  unfold issue at h
  cases found : d.addressMap.find? (fun r =>
      r.address == a.addr && r.space == a.space && r.width == a.width) with
  | none => simp [found] at h
  | some r =>
    simp only [found, Option.bind_eq_bind, Option.bind_some, guard, failure] at h
    simp only [hread, Bool.false_and, Bool.false_eq_true, ite_false] at h
    cases hr : d.read s r a.value with
    | none => simp [hr] at h
    | some v =>
      simp only [hr, Option.bind_some] at h
      split at h
      · split at h
        · have hq' : q = [] := List.isEmpty_iff.mp (by assumption)
          simp_all
        · simp at h
      · simp at h

/-- A successful read starts with an empty queue, including a
nondeterministic register whose sample the specification accepts. -/
theorem read_success_empty_queue (d : DeviceSpec) (s : d.State) (q : Queue)
    (a : Access) (hread : a.write = false)
    (h : (issue d s q a).isSome = true) : q = [] := by
  cases hr : issue d s q a with
  | none => simp [hr] at h
  | some p => exact (read_queue d s q a p.1 p.2 hread hr).1

/-- A read from a queue with a pending posted write fails, whatever the
register, its state, or the sampled value. -/
theorem pending_read_fails (d : DeviceSpec) (s : d.State) (w : Register × UInt64)
    (rest : Queue) (a : Access) (hread : a.write = false) :
    issue d s (w :: rest) a = none := by
  simp only [issue, hread, Bool.false_and, Bool.false_eq_true, ite_false]
  cases found : d.addressMap.find? (fun r =>
      r.address == a.addr && r.space == a.space && r.width == a.width) with
  | none => simp
  | some r =>
    simp only [Option.bind_eq_bind, Option.bind_some, guard, failure,
      List.isEmpty_cons]
    split <;> simp

/-- A read cannot bypass even a single posted write. For a deterministic
register the returned value must be the sample taken before clearing. -/
theorem read_iff (cfg : DeviceConfig) (s t : Bank) (q q' : Queue) (r : Register)
    (v : UInt64) (found : cfg.registers.find? (fun x =>
      x.address == r.address && x.space == r.space && x.width == r.width) = some r)
    (det : r.nondeterministic = false) :
    issue cfg.spec s q ⟨r.space, r.address, r.width, v, false⟩ = some (t, q') ↔
      q = [] ∧ r.fits v = true ∧ v = s.value r.space r.address ∧
      t = (if r.r2c then DeviceConfig.put s r 0 else s) ∧ q' = [] := by
  cases q <;> simp only [issue, DeviceConfig.spec, found, DeviceConfig.read, det,
    guard, failure, Option.bind_eq_bind, Option.bind_some]
  all_goals
    split <;> simp_all
  split <;> simp_all [@eq_comm Bank _ t, @eq_comm Queue _ q']

/-- Full readback characterization for a nondeterministic register: the
sample is arbitrary, but the queue must be empty on entry and on exit,
and read-to-clear still applies. -/
theorem read_iff_nondeterministic (cfg : DeviceConfig) (s t : Bank)
    (q q' : Queue) (r : Register) (v : UInt64)
    (found : cfg.registers.find? (fun x =>
      x.address == r.address && x.space == r.space && x.width == r.width) = some r)
    (nd : r.nondeterministic = true) :
    issue cfg.spec s q ⟨r.space, r.address, r.width, v, false⟩ = some (t, q') ↔
      q = [] ∧ r.fits v = true ∧
      t = (if r.r2c then DeviceConfig.put s r 0 else s) ∧ q' = [] := by
  cases q <;> simp only [issue, DeviceConfig.spec, found, DeviceConfig.read, nd,
    guard, failure, Option.bind_eq_bind, Option.bind_some]
  all_goals split <;> simp_all
  split <;> simp_all [@eq_comm Bank _ t]

theorem posted_invisible (d : DeviceSpec) (s : d.State) (q : Queue) (a : Access)
    (r : Register) (h : d.addressMap.find? (fun x =>
      x.address == a.addr && x.space == a.space && x.width == a.width) = some r)
    (fit : r.fits a.value = true) (w : a.write = true) (p : r.posted = true) :
    issue d s q a = some (s, q ++ [(r, a.value)]) := by
  simp [issue, h, fit, w, p, guard]

/-- Neither a sampled read nor a synchronous or posted write can create
completion credit. This includes read-to-clear and write-one-to-clear. -/
theorem issue_credit {cfg : DeviceConfig} {s t : Bank} {q q' : Queue} {a : Access}
    (h : issue cfg.spec s q a = some (t, q')) :
    t.completions = s.completions := by
  unfold issue at h
  cases he : cfg.spec.addressMap.find? (fun r =>
      r.address == a.addr && r.space == a.space && r.width == a.width) with
  | none => simp [he] at h
  | some r =>
    simp only [he, Option.bind_eq_bind, Option.bind_some, guard, failure] at h
    simp only [DeviceConfig.spec, DeviceConfig.read, guard, failure] at h
    repeat' first | simp at h | split at h
    all_goals obtain ⟨rfl, rfl⟩ := h; rfl

theorem flush_credit {cfg : DeviceConfig} {s t : Bank} {q q' : Queue}
    (h : flush cfg.spec s q = some (t, q')) :
    t.completions = s.completions := by
  cases q with
  | nil => contradiction
  | cons x _ =>
    obtain ⟨r, v⟩ := x
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
    rfl

/-- A queued write is checked at issue time. It must remain safe to
apply even if a reset or a completion intervenes before the flush. -/
def Valid (cfg : DeviceConfig) (s : Bank) (q : Queue) : Prop :=
  cfg.spec.invariant s ∧
  ∀ x ∈ q, x.1 ∈ cfg.registers ∧ x.1.posted = true ∧ x.1.fits x.2 = true

variable {cfg : DeviceConfig} {s t : Bank} {q q' : Queue}

theorem initial_valid (ok : cfg.validBank = true) : Valid cfg cfg.initial [] :=
  ⟨DeviceConfig.initial_invariant ok, by simp⟩

theorem issue_valid (ok : cfg.validBank = true) (inv : Valid cfg s q)
    {a : Access} (h : issue cfg.spec s q a = some (t, q')) : Valid cfg t q' := by
  unfold issue at h
  cases found : cfg.spec.addressMap.find? (fun r =>
      r.address == a.addr && r.space == a.space && r.width == a.width) with
  | none => simp [found] at h
  | some r =>
    have mem : r ∈ cfg.registers := List.mem_of_find?_eq_some found
    by_cases fit : r.fits a.value = true
    · by_cases posted : a.write && r.posted
      · obtain ⟨write, queued⟩ := Bool.and_eq_true_iff.mp posted
        have issued := posted_invisible cfg.spec s q a r found fit write queued
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (issued.symm.trans h))
        refine ⟨inv.1, ?_⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact inv.2 x hx
        · obtain rfl := List.mem_singleton.mp hx
          exact ⟨mem, queued, fit⟩
      · simp only [found, fit, ite_eq_right posted, guard, failure, Option.bind_eq_bind,
          Option.bind_some, ite_true] at h
        split at h <;> simp at h
        split at h
        · obtain ⟨rfl, rfl⟩ := h
          exact ⟨DeviceConfig.write_invariant ok inv.1 mem fit, by simp⟩
        · cases hr : cfg.spec.read s r a.value <;> simp [hr] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨DeviceConfig.read_invariant ok inv.1 mem hr, by simp⟩
    · simp [found, fit, guard, failure] at h

theorem flush_valid (ok : cfg.validBank = true) (inv : Valid cfg s q)
    (h : flush cfg.spec s q = some (t, q')) : Valid cfg t q' := by
  cases q with
  | nil => contradiction
  | cons x rest =>
    obtain ⟨r, v⟩ := x
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨mem, _, fit⟩ := inv.2 _ List.mem_cons_self
    exact ⟨DeviceConfig.write_invariant ok inv.1 mem fit,
      fun x hx => inv.2 x (List.mem_cons_of_mem _ hx)⟩

theorem drain_valid (ok : cfg.validBank = true) (inv : Valid cfg s q) :
    cfg.spec.invariant (drain cfg.spec s q) := by
  induction q generalizing s with
  | nil => exact inv.1
  | cons x q ih =>
    obtain ⟨r, v⟩ := x
    exact ih (s := DeviceConfig.write s r v) (flush_valid ok inv rfl)

/-- Draining an appended queue applies the first part, then the second. -/
theorem drain_append (d : DeviceSpec) (s : d.State) (q₁ q₂ : Queue) :
    drain d s (q₁ ++ q₂) = drain d (drain d s q₁) q₂ := by
  simp only [drain, List.foldl_append]

/-- One flush step leaves the eventual drained state unchanged. -/
theorem drain_of_flush (d : DeviceSpec) (s t : d.State) (q q' : Queue)
    (h : flush d s q = some (t, q')) : drain d s q = drain d t q' := by
  cases q with
  | nil => simp [flush] at h
  | cons x rest =>
    obtain ⟨r, v⟩ := x
    simp only [flush, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [drain, List.foldl_cons]

end Solver.Machine.Bus
