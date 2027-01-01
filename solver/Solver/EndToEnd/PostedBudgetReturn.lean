import Solver.EndToEnd.PostedBudget
import Solver.EndToEnd.PostedRetryReturn

/-! Construct drained output from finite status batches and relate the
completed writes to the prefix the caller can read after SYSRET. -/
namespace Solver.EndToEnd.PostedBudgetReturn
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.Machine.PolledOutput Solver.EndToEnd.WritePath

variable (c : Config) (i : CpuId) (d : DeviceId)

/-- Ready samples past the end of the copy cannot generate extra writes. -/
theorem sent (bs : List UInt8) (batches : List (List UInt8)) :
    PostedRetryReturn.sent c i d (PostedBudget.attempts c i d bs batches) =
      bs.take (batches.flatten.countP c.ready) := by
  rw [PostedRetryReturn.sent, PostedBudget.flatten, PostedOutput.observed_schedule]

/-- No capture is assumed. The translated source determines the payload
and each batch offers a finite number of status samples. The handler must
restore the saved frame and put the completed count in RAX as required by
`ReturnsPrefix`. The device guarantee ends at the drained register bank. -/
theorem execute {p : Platform} (valid : c.valid = true) (s : Memory.State p .sc)
    {site : UserCopy.Site} {space : Privilege.Space} {entries : Tlb} {priv : Region}
    {b : Arch.X86.State} {dst : UserCopy.Window}
    (copy : UserCopy.Verified site s.memory) (sep : Separate space entries priv)
    (bounds : CopyBounds priv b dst)
    (text : UserCopy.Protected (request space entries b dst) (count b) site.text 2)
    (table : UserCopy.Protected (request space entries b dst) (count b) site.record 12)
    (sender : UserCopy.Window) (batches : List (List UInt8)) :
    let q := request space entries b dst
    let r := UserCopy.run q s.memory (count b)
    let budget := batches.flatten.countP c.ready
    CopyOut.Alias sender.table sender.permit sender.cache sender.base dst r.done →
    ∀ z : DMA.State p (c.registerBank true).spec, z.memory = r.ram → z.bus d = [] →
    UserCopy.Exact q s.memory (count b) r ∧
    (∀ v, r.fault = some v → UserCopy.Recovery site.pc site.target v) ∧
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := r.ram } ∧
      path.length = 2 * r.done) ∧
    ∃ bs, prefixBytes space entries s.memory b r.done = some bs ∧ bs.length = r.done ∧
      let runs := PostedBudget.attempts c i d bs batches
      let seen := PostedRetryReturn.sent c i d runs
      PostedRetry.check c i d sender r runs = some (bs.drop budget) ∧
      seen = bs.take budget ∧ seen.length = min r.done budget ∧
      (seen.length = count b ↔ r.fault = none ∧ count b ≤ budget) ∧
      ∃ t, PostedRetry.Drained c i d z runs t ∧
        Steps (DMA.machine p (c.registerBank true).spec) z runs.flatten.flatten t ∧
        t.bus d = [] ∧ t.memory = r.ram ∧
        t.devices d = seen.foldl (applyByte c) (z.devices d) ∧
        ReturnsPrefix p i space entries priv b t.memory r.done seen (bs.drop budget) := by
  intro q r budget alias z same empty
  have ok := UserCopy.exact_copy q s.memory (count b) (safe sep bounds)
  obtain ⟨bs, src, len, payload⟩ := CopyOut.payload sender (PostedRetry.retry c i d) ok alias
  have checked : PostedRetry.check c i d sender r (PostedBudget.attempts c i d bs batches) =
      some (bs.drop budget) := by
    rw [PostedRetry.check, payload]
    exact PostedBudget.retry c i d bs batches
  obtain ⟨_, recover, path, _, _, _, run⟩ :=
    PostedRetryReturn.execute c i d valid s copy sep bounds text table sender _ _ alias
      checked z same empty
  rw [prefix_source_eq] at src
  refine ⟨ok, recover, path, bs, src, len, checked, sent c i d bs batches, ?_,
    PostedBudget.complete_iff c i d ok len batches, run⟩
  rw [sent, List.length_take, len, Nat.min_comm]

end Solver.EndToEnd.PostedBudgetReturn
