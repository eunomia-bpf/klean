import Solver.Llvm.Symbolic.RamLoop

/-! A loop that stores to translated RAM once per iteration, with the trip
count taken from an input. The trace and the final byte are established for
every 32-bit bound, including the page walk before the first store. -/
open Klean.Llvm Klean.Llvm.Effect Klean.Llvm.Effect.Hardware
open Klean.Llvm.Symbolic.Ram Solver.Core Solver.Machine

private def head : Block :=
  ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
      ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩],
    .cbr (.reg "c") "body" "done"⟩

private def body : Block :=
  ⟨"body", [⟨none, .store (.i 8) (.arg 1) (.arg 2) 1⟩,
      ⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩

private def done : Block := ⟨"done", [], .ret none⟩

private def fill : Fn :=
  { name := "fill", params := [], ret := .void,
    blocks := [⟨"entry", [], .br "head"⟩, head, body, done] }

private def routes : Binding where
  locate _ ptr _ := if ptr == ptrOf 2 0 then some ⟨32⟩ else none
  decode _ := none

private def tables (v : CpuVA) : Option PhysAddr := if v.addr == 32 then some 80 else none

private def writes (tr : Trace) : Nat :=
  tr.countP fun l => match l with | .vis (.memWrite ..) => true | _ => false

variable {p : Platform} {d : DeviceSpec}

/-- The live registers at a visit of the header after `k` iterations. -/
private def regs : Nat → List (String × Scalar)
  | 0 => []
  | k + 1 => [("next", .word (k + 1)), ("c", .word 1), ("i", .word k)]

private def frame (n byte k : Nat) (blk : Block) (pred : String) : Frame :=
  ⟨fill, blk, { mem := Mem.empty, regs := regs k, args := [n, ptrOf 2 0, byte], pred }⟩

/-- The header after `k` of `n` iterations, with `left` still to run. -/
private def AtHead (n byte left : Nat) (s : System p d) (post : Post p d) : Prop :=
  ∃ k tr₀, k + left = n ∧ writes tr₀ = k ∧
    (s.cpus 0).control = .running (frame n byte k head (if k = 0 then "entry" else "body")) ∧
    s.memorySys.tables 0 = tables ∧
    ((s.cpus 0).tlb ⟨32⟩ = none ∨ (s.cpus 0).tlb ⟨32⟩ = some 80) ∧
    (0 < k → s.memory 80 = byte.toUInt8) ∧
    ∀ tr t x, writes (tr₀ ++ tr) = n → (0 < n → t.memory 80 = byte.toUInt8) → post tr t x

/-- The registers once the header has chosen the body. -/
private def choices (k : Nat) : List (String × Scalar) :=
  ("c", .word 1) :: ("i", .word k) :: (if k = 0 then [] else [("next", .word k)])

private def entered (n byte k : Nat) : Frame :=
  ⟨fill, body, { mem := Mem.empty, regs := choices k, args := [n, ptrOf 2 0, byte], pred := "head" }⟩

/-- The shared store and the back edge, once the byte is translated. -/
private theorem translated {n byte k : Nat} (word : k + 1 < 2 ^ 32) (small : byte < 256)
    (s : System p d) (post : Post p d)
    (pc : (s.cpus 0).control = .running (entered n byte k))
    (hit : (s.cpus 0).tlb ⟨32⟩ = some 80)
    (tail : ∀ t : System p d, (t.cpus 0).control = .running (frame n byte (k + 1) head "body") →
      t.memorySys.tables = s.memorySys.tables → (t.cpus 0).tlb ⟨32⟩ = some 80 →
      t.memory 80 = byte.toUInt8 →
      Completes p d routes 0 t
        (fun tr => post (.vis (.memWrite 0 .normal 80 1 byte.toUInt64 .none) :: .tau :: .tau :: tr))) :
    Completes p d routes 0 s post := by
  have arg : privatePtr (entered n byte k).rt (.arg 1) = false := rfl
  have op : operand routes (s.cpus 0).control = some (⟨32⟩, 1) := by
    rw [pc]
    rfl
  have route : routed (p := p) (d := d) routes s 0 80 1 none = true := by
    have unmapped : ∀ a, routes.decode a = none := fun _ => rfl
    simp [routed, op, MMU.hitRange, hit, unmapped, show List.range 1 = [0] from rfl]
  have present : missing (p := p) (d := d) routes s 0 = none := by
    simp [missing, op, hit, show List.range 1 = [0] from rfl]
  have resolved : Hardware.resolve (p := p) (d := d) routes s 0 (entered n byte k).rt
      (ptrOf 2 0) 1 = some 80 := by
    simp [Hardware.resolve, routes, hit, guard, show List.range 1 = [0] from rfl]
  have value : evalVal (entered n byte k).rt 64 (.arg 1) = some (ptrOf 2 0) := rfl
  have data : evalScalar (entered n byte k).rt 8 (.arg 2) = some (.word byte) := rfl
  have narrow : maskU 8 byte = byte := Nat.mod_eq_of_lt small
  have req : Effect.next (Hardware.resolve (p := p) (d := d) routes s 0) (entered n byte k) =
      .vis (.store .normal 80 1 byte.toUInt64 .none) (fun
        | .faulted why => .faulted why
        | .unit => resume (entered n byte k) (body.body.drop 1) (entered n byte k).rt
        | .poison => .faulted "expected unit"
        | .word _ => .faulted "expected unit") := by
    have addr : access (Hardware.resolve (p := p) (d := d) routes s 0) (entered n byte k).rt
        (.i 8) (.arg 1) = some (80, 1) := by
      simp [access, arg, value, resolved, guard, typeSize, layout, layoutAux, tyDepth]
    have shape : (entered n byte k).block.body =
        ⟨none, .store (.i 8) (.arg 1) (.arg 2) 1⟩ :: body.body.drop 1 := rfl
    simp only [Effect.next, shape, internal, arg, addr, Ty.bits, data, narrow, Bool.false_eq_true,
      ↓reduceIte]
    congr 1
  have fits : byte.toUInt64.toNat < 2 ^ (8 * 1) := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat']
    omega
  refine .store pc present rfl req route fits ?_
  refine .advance (by rfl) (by rfl) ?_
  intro s1
  refine .advance (by rfl) (by rfl) ?_
  intro s2
  have add : (k + 1) % 4294967296 = k + 1 := Nat.mod_eq_of_lt word
  have stored : (DMA.writeLE s.memory 80 1 byte.toUInt64) 80 = byte.toUInt8 := by
    have whole : byte % 2 ^ 64 = byte := Nat.mod_eq_of_lt (by omega)
    simp [DMA.writeLE, Nat.toUInt64, Nat.toUInt8, whole]
  refine tail s2 ?_ rfl hit stored
  simp (config := {zetaDelta := true}) [setControl, resume, Rt.arrive, Rt.bindResult, Rt.set,
    mask, deferred, evalBinop, maskU]
  rw [add]
  cases k <;> rfl

/-- The rest of an iteration, starting at the body with or without a cached
translation. -/
private theorem iterate {n byte left k : Nat} (bound : n < 2 ^ 32) (small : byte < 256)
    (count : k + left = n) (more : k < n) {tr₀ : Trace} (emitted : writes tr₀ = k)
    (s : System p d) (post : Post p d)
    (pc : (s.cpus 0).control = .running (entered n byte k))
    (table : s.memorySys.tables 0 = tables)
    (cached : (s.cpus 0).tlb ⟨32⟩ = none ∨ (s.cpus 0).tlb ⟨32⟩ = some 80)
    (spec : ∀ tr t x, writes (tr₀ ++ tr) = n →
      (0 < n → t.memory 80 = byte.toUInt8) → post tr t x)
    (again : ∀ left' t next, left' < left → AtHead n byte left' t next →
      Completes p d routes 0 t next) :
    Completes p d routes 0 s post := by
  have issue : ∀ (s : System p d) (post : Post p d),
      (s.cpus 0).control = .running (entered n byte k) → s.memorySys.tables 0 = tables →
      (s.cpus 0).tlb ⟨32⟩ = some 80 →
      (∀ tr t x, writes (tr₀ ++ tr) = n →
        (0 < n → t.memory 80 = byte.toUInt8) → post tr t x) →
      Completes p d routes 0 s post := by
    intro s post pc table hit spec
    refine translated (by omega) small s post pc hit fun t head tables' hit' stored => ?_
    refine again (left - 1) t _ (by omega)
      ⟨k + 1, tr₀ ++ [.vis (.memWrite 0 .normal 80 1 byte.toUInt64 .none)], by omega, ?_,
        head, tables' ▸ table, .inr hit', fun _ => stored, fun tr u x total mem => ?_⟩
    · simpa [writes, List.countP_append] using emitted
    · refine spec _ u x ?_ mem
      simpa [writes, List.countP_append, List.countP_cons] using total
  rcases cached with miss | hit
  · have op : operand routes (s.cpus 0).control = some (⟨32⟩, 1) := by
      rw [pc]
      rfl
    have needed : missing (p := p) (d := d) routes s 0 = some ⟨32⟩ := by
      simp [missing, op, miss, show List.range 1 = [0] from rfl]
    have mapped : MMU.walk (s.memorySys.tables 0) ⟨32⟩ = some 80 := by
      rw [table]
      rfl
    refine .walk needed miss mapped (issue _ _ ?_ table ?_ fun tr t x total mem => ?_)
    · simpa [DMA.update] using pc
    · simp [DMA.update, MMU.translate, miss, mapped]
    · refine spec _ t x ?_ mem
      simpa [writes, List.countP_append, List.countP_cons] using total
  · exact issue s post pc table hit spec

private theorem from_head {n byte left : Nat} (bound : n < 2 ^ 32) (small : byte < 256)
    (s : System p d) (post : Post p d) (inv : AtHead n byte left s post)
    (again : ∀ left' t next, left' < left → AtHead n byte left' t next →
      Completes p d routes 0 t next) :
    Completes p d routes 0 s post := by
  obtain ⟨k, tr₀, count, emitted, pc, table, cached, stored, spec⟩ := inv
  have word : k < 2 ^ 32 := by omega
  by_cases more : k < n
  · refine .at_control pc ?_
    cases k
    all_goals
      refine .advance (by rfl) (by rfl) ?_
      intro s1
      refine .advance (by rfl) (by rfl) ?_
      intro s2
      refine .jump (f := ⟨fill, { head with body := [] }, _⟩) (dest := "body") (blk := body)
        (by rfl) (by rfl) (by rfl) ?_ (by rfl) ?_
      · simp (config := {zetaDelta := true}) [head, frame, regs, finish, controlWord, evalVal, evalScalar,
          Rt.get, Rt.set, Rt.bindResult, Rt.phiSource, maskU, mask, Ty.bits, Scalar.concrete,
          Nat.mod_eq_of_lt, word, bound, more]
      · refine iterate bound small count more emitted _ _ ?_ table cached
          (fun tr t x total mem => spec _ t x ?_ mem) again
        · simp (config := {zetaDelta := true}) [setControl, head, frame, regs, entered, choices,
            Rt.arrive, Rt.bindResult, Rt.set, Rt.phiSource, maskU, mask, Ty.bits,
            Nat.mod_eq_of_lt, word, bound, more]
        simpa [writes, List.countP_append, List.countP_cons] using total
  · have last : k = n := by omega
    refine .at_control pc ?_
    cases k
    all_goals
      refine .advance (by rfl) (by rfl) ?_
      intro s1
      refine .advance (by rfl) (by rfl) ?_
      intro s2
      refine .jump (f := ⟨fill, { head with body := [] }, _⟩) (dest := "done") (blk := done)
        (by rfl) (by rfl) (by rfl) ?_ (by rfl) ?_
      · simp (config := {zetaDelta := true}) [head, frame, regs, finish, controlWord, evalVal, evalScalar,
          Rt.get, Rt.set, Rt.bindResult, Rt.phiSource, maskU, mask, Ty.bits, Scalar.concrete,
          Nat.mod_eq_of_lt, word, bound, more]
      · refine .advance (by rfl) (by rfl) ?_
        intro s3
        refine .stop (by rfl) (spec _ _ _ ?_ fun positive => stored (by omega))
        simpa [writes, List.countP_append, List.countP_cons] using emitted.trans last

/-- For every 32-bit bound the loop returns after exactly that many shared
stores, and the byte holds the stored value. -/
private theorem fill_completes {n byte : Nat} (bound : n < 2 ^ 32) (small : byte < 256)
    (s : System p d)
    (pc : enter fill [n, ptrOf 2 0, byte] {mem := Mem.empty} = some (s.cpus 0).control)
    (table : s.memorySys.tables 0 = tables) (empty : (s.cpus 0).tlb ⟨32⟩ = none) :
    Completes p d routes 0 s (fun tr t _ =>
      writes tr = n ∧ (0 < n → t.memory 80 = byte.toUInt8)) := by
  have start : (s.cpus 0).control = .running
      ⟨fill, ⟨"entry", [], .br "head"⟩, { mem := Mem.empty, args := [n, ptrOf 2 0, byte] }⟩ :=
    (Option.some.inj pc).symm
  refine .at_control start (.advance (by rfl) (by rfl) ?_)
  intro s1
  refine .loop (rel := (· < ·)) Nat.lt_wfRel.wf (AtHead n byte) (fun _ => from_head bound small)
    (a := n) ⟨0, [.tau], by omega, rfl, rfl, table, .inl empty, by omega,
      fun tr t x total mem => ⟨?_, mem⟩⟩
  simpa [writes, List.countP_cons] using total
