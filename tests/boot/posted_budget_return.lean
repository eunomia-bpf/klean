import Solver.EndToEnd.PostedBudgetReturn

namespace PostedBudgetReturnTest
open Solver.Core Solver.Machine Solver.Machine.Privilege Solver.EndToEnd Solver.EndToEnd.WritePath

-- Only the first two source addresses are user accessible.
private def space : Privilege.Space := ⟨fun v => some v.addr, fun v => decide (v.addr < 9)⟩
private def priv : Region := fun a => !space.permitted ⟨a⟩
private def cold : Tlb := fun _ => none
private def dst : UserCopy.Window := ⟨60, space.kernel, cold, fun _ _ => true⟩
private def caller (n : BitVec 64) : Arch.X86.State :=
  ⟨{ regs := (({} : _root_.X86.Regs).set .rsi 7).set .rdx n, rip := 1 }, .user,
    fun _ => 0, (fun | .efer => 1 | .lstar => 80 | _ => 0), 0, false, []⟩

private def site : UserCopy.Site := ⟨16, 16, 32, 32, 5, 44, 1, 0, 0⟩
private def ram : PhysicalMemory := fun a =>
  if a = 16 then 0xf3 else if a = 17 then 0xa4
  else if 32 ≤ a ∧ a < 44 then
    [240, 255, 255, 255, 8, 0, 0, 0, 5, 0, 0, 0][a.toNat - 32]?.getD 0
  else if a = 80 then 0x48 else if a = 81 then 0x0f else if a = 82 then 7
  else a.toUInt8

private def result (n : BitVec 64) :=
  UserCopy.run (request space cold (caller n) dst) ram (count (caller n))
private def ports : PolledOutput.Config := ⟨.pio 5 6, 2⟩
private def surplus : List (List UInt8) := [[2], [0], [3, 2], [2]]
private def scarce : List (List UInt8) := [[0], [], [2], [0]]

example : (result 3).fault = some 9 ∧ (result 2).fault = none ∧
    surplus.flatten.countP ports.ready = 4 ∧ scarce.flatten.countP ports.ready = 1 :=
  by decide +kernel

private theorem separate : Separate space cold priv := by
  intro v pa ok hit
  rcases hit with walk | cached
  · change some v.addr = some pa at walk
    cases walk
    simp [priv, ok]
  · cases cached

private def handler {p : Platform} (w : LinkedBlock.State p) (n : BitVec 64) (k : Nat) :=
  let a := Arch.X86.syscall (caller n)
  let state := { a with isa := a.isa.setReg .q .rax (BitVec.ofNat 64 k) }
  { w with memory := (result n).ram, cpus := fun j =>
      { w.cpus j with tlb := fun _ => none, arch := state } }

private def Returns (n : BitVec 64) (polls : List (List UInt8)) (sent rest : List UInt8) : Prop :=
  ∀ {p : Platform} (s : Memory.State p .sc), s.memory = ram →
    ∀ z : DMA.State p (ports.registerBank true).spec, z.memory = (result n).ram → z.bus 1 = [] →
    ∀ (w : LinkedBlock.State p) (cfg : Arch.X86.Config),
    let runs := PostedBudget.attempts ports 0 1 [7, 8] polls
    let budget := polls.flatten.countP ports.ready
    PostedRetry.check ports 0 1 dst (result n) runs = some rest ∧
    (∃ t, PostedRetry.Drained ports 0 1 z runs t ∧ t.bus 1 = [] ∧
      t.devices 1 = sent.foldl (PolledOutput.applyByte ports) (z.devices 1)) ∧
    ∃ u, (SyscallEntry.returnMachine p space cfg 0).step
        (handler w n (min (result n).done budget)) (.vis (.syscallReturn 0)) u ∧
      ((u.cpus 0).arch.isa.regs.get .rax).toNat = sent.length ∧
      (((u.cpus 0).arch.isa.regs.get .rax).toNat = n.toNat ↔
        (result n).fault = none ∧ n.toNat ≤ budget) ∧
      prefixBytes space (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch 2 = some [7, 8] ∧
      prefixBytes space (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch
        ((u.cpus 0).arch.isa.regs.get .rax).toNat = some sent

private theorem check (n : BitVec 64) (size : n = 2 ∨ n = 3)
    (polls : List (List UInt8)) (sent rest : List UInt8)
    (out : [7, 8].take (polls.flatten.countP ports.ready) = sent)
    (left : [7, 8].drop (polls.flatten.countP ports.ready) = rest) :
    Returns n polls sent rest := by
  intro p s start z same empty w cfg runs budget
  have verified : UserCopy.Verified site s.memory := by
    rw [start]
    exact UserCopy.verified (by rfl) (by decide +kernel) (by decide)
  have bounds : CopyBounds priv (caller n) dst := by
    have bound : count (caller n) ≤ 3 := by rcases size with rfl | rfl <;> decide +kernel
    have distinct : ∀ j < 3, ∀ i < j, ∀ d, dst.resolve i = some d → dst.resolve j ≠ some d :=
      by decide +kernel
    refine ⟨?_, ?_, ?_, fun i j d lt hj => distinct j (Nat.lt_of_lt_of_le hj bound) i lt d⟩
    all_goals rcases size with rfl | rfl <;> decide +kernel
  have alias : CopyOut.Alias dst.table dst.permit dst.cache dst.base dst (result n).done := by
    refine ⟨by rcases size with rfl | rfl <;> decide +kernel, fun j _ b hit => ⟨?_, rfl⟩⟩
    simpa [UserCopy.Window.resolve, UserCopy.Window.va, dst, guard] using hit
  obtain ⟨_, _, _, bs, src, _, accepted, seen, limit, complete, t, drained, _, clear, mem, bank, leave⟩ :=
    PostedBudgetReturn.execute ports 0 1 (by decide +kernel) s verified separate bounds
      (by rcases size with rfl | rfl <;> unfold UserCopy.Protected <;> decide +kernel)
      (by rcases size with rfl | rfl <;> unfold UserCopy.Protected <;> decide +kernel)
      dst polls (by rw [start]; exact alias) z (by rw [start]; exact same) empty
  rw [start] at src accepted limit complete mem leave
  have copied : (result n).done = 2 := by rcases size with rfl | rfl <;> decide +kernel
  have read : prefixBytes space cold ram (caller n) 2 = some [7, 8] := by
    rcases size with rfl | rfl <;> decide +kernel
  rw [← copied] at read
  obtain rfl : bs = [7, 8] := Option.some.inj (src.symm.trans read)
  rw [seen, out] at bank limit complete leave
  rw [left] at accepted
  have saved : Saved (caller n) ((handler w n sent.length).cpus 0).arch := by
    intro r h
    cases r <;> first | rfl | contradiction
  have bytes : (Image.fetch (result n).ram 80 3).map UInt8.toBitVec =
      Solver.Isa.Syscall.Direction.leave.bytes := by rcases size with rfl | rfl <;> decide +kernel
  have sce : (((handler w n sent.length).cpus 0).arch.read .efer)[0] = true := by
    change (1#64)[0] = true
    simp
  obtain ⟨u, step, _, _, amount, full, returned⟩ :=
    leave cfg (handler w n sent.length) mem.symm saved rfl rfl rfl sce
      (by rcases size with rfl | rfl <;> decide +kernel) 80 3
      (by change TranslatedBlock.Maps space.kernel cold 80 80 3
          unfold TranslatedBlock.Maps
          decide +kernel) bytes
      (by change TranslatedBlock.Maps space.user (space.restrict cold) 3 3 1
          unfold TranslatedBlock.Maps
          decide +kernel) separate (fun _ _ => rfl)
  rw [← out, List.take_append_drop] at full
  rw [limit] at step
  refine ⟨accepted, ⟨t, drained, clear, bank⟩, u, step, amount, ?_, copied ▸ full, returned⟩
  rw [← amount] at complete
  exact complete

-- Surplus readiness cannot cover a fault. With a complete copy the
-- same batches suffice, while one ready sample leaves the second byte.
example : Returns 3 surplus [7, 8] [] := check 3 (.inr rfl) surplus _ _ rfl rfl
example : Returns 2 surplus [7, 8] [] := check 2 (.inl rfl) surplus _ _ rfl rfl
example : Returns 2 scarce [7] [8] := check 2 (.inl rfl) scarce _ _ rfl rfl

end PostedBudgetReturnTest
