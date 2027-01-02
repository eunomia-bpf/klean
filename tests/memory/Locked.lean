import Solver.Isa.LockedAtomic

/-! Locked increments on a shared word, and the update lost without LOCK. -/
open _root_.X86 EDSL.Concurrency.TSOWord Solver.Isa.LockedAtomic

namespace LockedTest

private def mem (lock : Bool) : Operand := .mem { base := some .rsi, lock := lock }

def inc : Instr := ⟨.un .inc .q (mem true), 4⟩

theorem incReceipt : Receipt inc := receipt inc (by decide)

example : supported (.xadd .q (mem true) .rdi) = true := by decide
example : supported (.cmpxchg .d (mem true) .rdi) = true := by decide
example : supported (.xchg .q (.reg .rdi) (mem true)) = true := by decide
/- No LOCK prefix, no stored value, and a source register that moves the address. -/
example : supported (.un .inc .q (mem false)) = false := by decide
example : supported (.bit .bt .q (mem true) (.imm 0)) = false := by decide
example : supported (.xadd .q (mem true) .rsi) = false := by decide

/-- A peer buffers a store while the lock is held. It cannot reach shared
memory first, so the locked increment still reads 0 and leaves 1. -/
def idle : State Unit := ⟨fun _ => some 0, fun _ => [], none⟩

private def taken : State Unit := acquire idle 0
private def peer : State Unit := writeBuffered taken 1 () 7
private def written : State Unit := writeBuffered peer 0 () 1
private def published : State Unit := publish written 0 [] () 1

private theorem interleaved : Path taken [.write 1 () 7, .read 0 () 0, .write 0 () 1, .tau]
    published :=
  .cons .writeBuffer
    (.cons (.readMemory (.inr rfl) rfl (by simp [taken, writeBuffered, setBuffer,
        acquire, idle, NoPending]))
      (.cons .writeBuffer
        (.cons (.publishOldest (.inr rfl) (by rfl)) (.nil _))))

example : (release published).memory () = some 1 := by
  have h := atomic (a := ()) (old := 0) (new := some 1) (.lock rfl rfl) interleaved
    (.unlock (tid := 0) rfl rfl) (by decide)
  rw [h.2.1]
  rfl

/-- Without LOCK both processors read 0 and shared memory ends at 1. -/
theorem lostUpdate : ∃ t : State Unit,
    Path idle [.read 0 () 0, .read 1 () 0, .write 0 () 1, .write 1 () 1, .tau, .tau] t ∧
      t.memory () = some 1 := by
  have first : Step idle (.read 0 () 0) idle :=
    .readMemory (.inl rfl) rfl (by simp [idle, NoPending])
  have second : Step idle (.read 1 () 0) idle :=
    .readMemory (.inl rfl) rfl (by simp [idle, NoPending])
  let a := writeBuffered idle 0 () 1
  let b := writeBuffered a 1 () 1
  let c := publish b 0 [] () 1
  let d := publish c 1 [] () 1
  have drain0 : Step b .tau c := .publishOldest (.inl rfl) (by rfl)
  have drain1 : Step c .tau d := .publishOldest (.inl rfl) (by rfl)
  exact ⟨d, .cons first (.cons second (.cons .writeBuffer (.cons .writeBuffer
    (.cons drain0 (.cons drain1 (.nil _)))))), rfl⟩

end LockedTest
