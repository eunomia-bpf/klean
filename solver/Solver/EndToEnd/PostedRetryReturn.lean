import Solver.EndToEnd.PostedRetry
import Solver.EndToEnd.WritePath

/-! Posted attempts share a single copy. Each completed attempt leaves
the next attempt exactly the bytes still owed to the caller. -/
namespace Solver.EndToEnd.PostedRetryReturn
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Bytes observed across all completed attempts, in capture order. -/
def sent (attempts : List (List Trace)) : List UInt8 :=
  observe c i d attempts.flatten.flatten

theorem sent_append (xs ys : List (List Trace)) :
    sent c i d (xs ++ ys) = sent c i d xs ++ sent c i d ys := by
  simp only [sent, List.flatten_append, observe, List.filterMap_append]

private theorem payload {bs rest : List UInt8} {attempts : List (List Trace)}
    (accepted : PostedRetry.retry c i d bs attempts = some rest) :
    sent c i d attempts ++ rest = bs := by
  induction attempts generalizing bs with
  | nil => exact (Option.some.inj accepted).symm
  | cons chunks more ih =>
    rw [PostedRetry.retry, List.foldlM_cons] at accepted
    obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨replayed, dropped⟩ :=
      (PostedOutput.Stream.checkChunks_iff c i d bs mid chunks).mp first
    rw [← List.singleton_append, sent_append, List.append_assoc, ih later, ← dropped]
    simp only [sent, List.flatten_cons, List.flatten_nil, List.append_nil,
      ← PostedOutput.replay_sound c i d replayed, PostedOutput.observed_schedule,
      List.take_append_drop]

/-- A boundary can be chosen after any number of complete attempts,
including busy attempts. Replay resumes on precisely the remaining bytes. -/
theorem split {sender : UserCopy.Window} {r : UserCopy.Result} {rest : List UInt8}
    (xs ys : List (List Trace))
    (accepted : PostedRetry.check c i d sender r (xs ++ ys) = some rest) :
    PostedRetry.check c i d sender r xs = some (sent c i d ys ++ rest) ∧
    PostedRetry.retry c i d (sent c i d ys ++ rest) ys = some rest := by
  unfold PostedRetry.check at *
  obtain ⟨bs, read, ran⟩ := Option.bind_eq_some_iff.mp accepted
  rw [PostedRetry.retry, List.foldlM_append] at ran
  obtain ⟨mid, first, later⟩ := Option.bind_eq_some_iff.mp ran
  rw [payload c i d (bs := mid) (attempts := ys) later]
  exact ⟨Option.bind_eq_some_iff.mpr ⟨bs, read, first⟩, later⟩

/-- One faultable copy and a finite sequence of drained attempts.
The handler must restore the frame and place the cumulative completed
count in RAX. The observation stops at the device register bank. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {site : UserCopy.Site} {space : Privilege.Space} {entries : Tlb} {priv : Region}
    {b : Arch.X86.State} {dst : UserCopy.Window}
    (copy : UserCopy.Verified site s.memory) (sep : Separate space entries priv)
    (bounds : CopyBounds priv b dst)
    (text : UserCopy.Protected (request space entries b dst) (count b) site.text 2)
    (table : UserCopy.Protected (request space entries b dst) (count b) site.record 12)
    (sender : UserCopy.Window) (attempts : List (List Trace)) (rest : List UInt8) :
    let q := request space entries b dst
    let r := UserCopy.run q s.memory (count b)
    let seen := sent c i d attempts
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    PostedRetry.check c i d sender r attempts = some rest →
    ∀ z : DMA.State p (c.registerBank true).spec, z.memory = r.ram → z.bus d = [] →
    UserCopy.Exact q s.memory (count b) r ∧
    (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    prefixBytes space entries s.memory b r.done = some (seen ++ rest) ∧
    seen.length + rest.length = r.done ∧
    (∀ xs ys, attempts = xs ++ ys →
      prefixBytes space entries s.memory b (sent c i d xs).length = some (sent c i d xs) ∧
      PostedRetry.check c i d sender r xs = some (sent c i d ys ++ rest) ∧
      PostedRetry.retry c i d (sent c i d ys ++ rest) ys = some rest) ∧
    ∃ t, PostedRetry.Drained c i d z attempts t ∧
      Steps (DMA.machine p (c.registerBank true).spec) z attempts.flatten.flatten t ∧
      t.bus d = [] ∧ t.memory = r.ram ∧
      t.devices d = seen.foldl (applyByte c) (z.devices d) ∧
      ReturnsPrefix p i space entries priv b t.memory r.done seen rest := by
  intro q r seen alias accepted z same empty
  obtain ⟨ok, _, recover, _, bs, _, _, read, _, returned⟩ :=
    copy_return s i copy sep bounds text table
  obtain ⟨_, path, src, size, t, drained, steps, clear, mem, bank⟩ :=
    PostedRetry.execute c i d valid s (safe sep bounds) sender alias accepted z same empty
  rw [prefix_source_eq, read] at src
  obtain rfl := Option.some.inj src
  refine ⟨ok, recover, path, read, size, ?_, t, drained, steps, clear, mem, bank,
    returns_prefix mem size ok.bound returned⟩
  intro xs ys eq
  refine ⟨?_, split c i d xs ys (eq ▸ accepted)⟩
  change prefixBytes space entries s.memory b r.done = some (sent c i d attempts ++ rest) at read
  change (sent c i d attempts).length + rest.length = r.done at size
  rw [eq, sent_append, List.length_append] at size
  rw [eq, sent_append, List.append_assoc] at read
  rw [prefix_take read (by omega : (sent c i d xs).length ≤ r.done), List.take_left]

end Solver.EndToEnd.PostedRetryReturn
