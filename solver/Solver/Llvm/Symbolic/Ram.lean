import Solver.Llvm.Effect

/-!
Symbolic paths through translated RAM. One unit of fuel pays for one machine
step, including a single byte translation on a miss. Existing hits win over
the tables. Only successful returns certify a path. This scheduler exhibits
one uninterrupted execution under the supplied binding and freeze choices.
-/
namespace Klean.Llvm.Symbolic.Ram
open Solver.Core Solver.Machine Effect Effect.Hardware

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}

private theorem fits (w : Nat) (x : Word) :
    (maskU w x).toUInt64.toNat < 2 ^ (8 * typeSize (.i w)) := by
  have le : w ≤ 8 * typeSize (.i w) := by
    cases w <;> simp [typeSize, layout, layoutAux, tyDepth] <;> omega
  have lt := Nat.mod_lt x (Nat.pow_pos (n := w) (by decide : 0 < 2))
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) le))

/-- Restrict memory operations to scalar integers and refuse placeholder
instructions whose aggregate or instruction semantics are unavailable. -/
def supported (f : Frame) : Bool :=
  match f.block.body with
  | [] => true
  | st :: _ => match st.body with
    | .extram .. | .insertvalue .. | .extractvalue .. => false
    | .load (.i _) .. | .store (.i _) .. => true
    | .load .. | .store .. => false
    | _ => true

private theorem store_fits {resolve : Resolve} {f : Frame} {pa w x k}
    (ok : supported f = true)
    (req : next resolve f = .vis (.store .normal pa w x .none) k) :
    x.toNat < 2 ^ (8*w) := by
  cases eq : f.block.body with
  | nil => simp [next, eq, fault] at req; split at req <;> grind [fault]
  | cons st rest =>
    cases st with
    | mk name inst =>
      simp only [next, eq] at req
      split at req
      · split at req <;> simp [fault] at req
      cases inst <;> simp [fault] at req
      all_goals try split at req <;> simp at req
      rename_i ty ptr val align _ _ _ addr n y haddr hval
      cases ty <;> simp [supported, eq] at ok
      rename_i bits _
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := req
      simp [access, Option.bind_eq_some_iff, guard] at haddr
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := haddr
      exact fits bits y

structure Move (p : Platform) (d : DeviceSpec) (b : Binding) (s : System p d) where
  label : Label
  dest : System p d
  sound : Interleave p d b s label dest
  pinned : dest.iommu = s.iommu

/-- Look for a missing granule of the current access, including interior bytes. -/
def missing (b : Binding) (s : System p d) (c : CpuId) : Option CpuVA := do
  let (v, w) ← operand b (s.cpus c).control
  let byte := fun i : Nat => CpuVA.mk (v.addr.toNat + i).toUInt64
  return byte (← (List.range w).find? fun i => ((s.cpus c).tlb (byte i)).isNone)

/-- Choose the physical representation zero for a poison store. The mark
survives independently and a subsequent load still produces poison. -/
def tick (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) (s : System p d) :
    Option (Move p d b s) := do
  if let some v := missing (p := p) (d := d) b s c then
    if miss : (s.cpus c).tlb v = none then
      guard (MMU.walk (s.memorySys.tables c) v).isSome
      return ⟨_, _, .hardware (.walk (base := Effect.platform p) (d := d) s c v miss), rfl⟩
    failure
  match pc : (s.cpus c).control with
  | .running f =>
    if ok : supported f then
      match h : next (Hardware.resolve (p := p) (d := d) b s c) f with
      | .tau t =>
        if idle : operand b (s.cpus c).control = none then
          return ⟨_, _, .cpu c (by simp [Ready, idle]) (.tau s f t pc h), rfl⟩
        failure
      | .ret x =>
        if idle : operand b (s.cpus c).control = none then
          return ⟨_, _, .cpu c (by simp [Ready, idle]) (.ret s f x pc h), rfl⟩
        failure
      | .vis (.load .normal pa w .none) k =>
        if r : routed (p := p) (d := d) b s c pa w none then
          return ⟨_, _, .cpu c (routed_ready r) (.vis s _ f _ k _ _ pc h
            (.read s c pa w r)), rfl⟩
        failure
      | .vis (.store .normal pa w x .none) k =>
        if r : routed (p := p) (d := d) b s c pa w none then
          return ⟨_, _, .cpu c (routed_ready r) (.vis s _ f _ k _ _ pc h
            (.write s c pa w x r (store_fits ok h))), rfl⟩
        failure
      | .vis (.storePoison pa w) k =>
        if r : routed (p := p) (d := d) b s c pa w none then
          return ⟨_, _, .cpu c (routed_ready r) (.vis s _ f _ k _ _ pc h
            (.writePoison s c pa w 0 r (by simp [Nat.pow_pos]))), rfl⟩
        failure
      | _ => failure
    else failure
  | _ => failure

def run (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    Nat → System p d → Option (Trace × System p d)
  | 0, s => match (s.cpus c).control with
    | .halted _ => some ([], s)
    | _ => none
  | fuel + 1, s => match (s.cpus c).control with
    | .halted _ => some ([], s)
    | _ => do
      let m ← tick p d b c s
      let (tr, t) ← run p d b c fuel m.dest
      return (m.label :: tr, t)

theorem run_sound {s t : System p d} {fuel tr}
    (ok : run p d b c fuel s = some (tr, t)) :
    Steps (Hardware.machine p d b) s tr t ∧ tr.length ≤ fuel ∧ t.iommu = s.iommu ∧
      ∃ x, (t.cpus c).control = .halted x := by
  induction fuel generalizing s tr with
  | zero =>
    cases pc : (s.cpus c).control <;> simp [run, pc] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨.refl _, Nat.le_refl _, rfl, _, pc⟩
  | succ fuel ih =>
    rw [run] at ok
    split at ok
    next x pc =>
      cases ok
      exact ⟨.refl _, Nat.zero_le _, rfl, x, pc⟩
    next =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.exists, Prod.mk.injEq] at ok
      obtain ⟨m, _, tail, _, path, rfl, rfl⟩ := ok
      obtain ⟨steps, len, pins, done⟩ := ih path
      exact ⟨.step m.sound steps, Nat.succ_le_succ len, pins.trans m.pinned, done⟩

abbrev Post (p : Platform) (d : DeviceSpec) := Trace → System p d → Scalar → Prop

def Returns (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (fuel : Nat) (s : System p d) (post : Post p d) : Prop :=
  ∃ tr t x, run p d b c fuel s = some (tr, t) ∧ (t.cpus c).control = .halted x ∧ post tr t x

variable {s : System p d} {fuel : Nat} {post : Post p d}

theorem machine_path (h : Returns p d b c fuel s post) :
    ∃ tr t x, Steps (Hardware.machine p d b) s tr t ∧ tr.length ≤ fuel ∧ t.iommu = s.iommu ∧
      (t.cpus c).control = .halted x ∧ post tr t x := by
  obtain ⟨tr, t, x, ok, done, spec⟩ := h
  obtain ⟨path, len, pins, _⟩ := run_sound ok
  exact ⟨_, _, _, path, len, pins, done, spec⟩

/-- A previously issued read can still observe the output byte after an
IOTLB invalidation. The bank records the physical representation, including
for a marked byte. Raising the configured vector consumes completion credit.
This is a possible trace of the specified bank, with no delivery guarantee. -/
theorem dma_read_irq {cfg : DeviceConfig} {s : System p cfg.spec} {post : Post p cfg.spec}
    (h : Returns p cfg.spec b c fuel s post) (tx : Transfer)
    (pending : tx ∈ s.iommu.outstanding) (read : tx.payload = none) :
    ∃ tr t x u, post tr t x ∧ (t.cpus c).control = Control.halted x ∧
      Steps (Hardware.machine p cfg.spec b) s tr t ∧
      Steps (Hardware.machine p cfg.spec b) t
        [.vis (.iommuInvalidate tx.dev (some tx.va.addr)), .vis (.dmaCompletion tx.dev tx.id),
         .vis (.irqRaise tx.dev cfg.vector)] u ∧
      (u.devices tx.dev : Bank).lastData = t.memory tx.pa ∧
      u.memory = t.memory ∧ u.iommu.outstanding = s.iommu.outstanding.erase tx ∧
      u.irq = (tx.dev, cfg.vector) :: t.irq := by
  obtain ⟨tr, t, x, path, _, pins, done, spec⟩ := machine_path h
  let dev : Bank := t.devices tx.dev
  let finished := { dev with completions := dev.completions + 1, lastData := t.memory tx.pa }
  let raised := { finished with completions := finished.completions - 1 }
  have pend : tx ∈ (IommuState.invalidate t.iommu tx.dev (some tx.va)).outstanding := by
    rw [IommuState.invalidate_preserves_dma, pins]
    exact pending
  refine ⟨tr, t, x, _, spec, done, path, .step (.hardware (.invalidate _ tx.dev (some tx.va)))
    (.step (.hardware (.complete (base := Effect.platform p) (d := cfg.spec) _ tx finished pend (by rfl)))
      (.step (.hardware (.raise (base := Effect.platform p) (d := cfg.spec) _
        tx.dev cfg.vector raised ?_)) (.refl _))), ?_, ?_, ?_, rfl⟩
  · change cfg.advance (DMA.update t.devices tx.dev finished tx.dev) (.raise cfg.vector) raised
    simp [DMA.update, DeviceConfig.advance, raised, finished]
  · simp [DMA.update, raised, finished]
  · simp [DMA.commit, read]
  · change t.iommu.outstanding.erase tx = _
    rw [pins]

theorem stop {x} (pc : (s.cpus c).control = .halted x) (result : post [] s x) :
    Returns p d b c fuel s post := by
  exact ⟨[], s, x, by cases fuel <;> simp [run, pc], pc, result⟩

/-- Bind each successor once. Keeping the intermediate state shared avoids
re-expanding the preceding control, table and memory updates at every use. -/
theorem advance {f m} (pc : (s.cpus c).control = .running f)
    (step : tick p d b c s = some m)
    (tail : let t := m.dest
      Returns p d b c fuel t (fun tr => post (m.label :: tr))) :
    Returns p d b c (fuel + 1) s post := by
  obtain ⟨tr, t, x, ok, done, spec⟩ := tail
  exact ⟨_, _, _, by rw [run, pc]; simp [step, ok], done, spec⟩

private theorem silent {f nextPc}
    (pc : (s.cpus c).control = .running f)
    (idle : operand b (s.cpus c).control = none) (ok : supported f = true)
    (step : next (Hardware.resolve (p := p) (d := d) b s c) f = .tau nextPc)
    (tail : Returns p d b c fuel (setControl (p := DMA.platform p d) s c nextPc)
      (fun tr => post (.tau :: tr))) :
    Returns p d b c (fuel + 1) s post := by
  let m : Move p d b s := ⟨_, _, .cpu c (by simp [Ready, idle]) (.tau s f _ pc step), rfl⟩
  refine advance (m := m) pc ?_ tail
  have noMiss : missing (p := p) (d := d) b s c = none := by simp [missing, idle]
  simp [tick, noMiss, idle, m]
  split
  · rename_i g hg
    have eq := Control.running.inj (pc.symm.trans hg)
    subst g
    simp only [ok, ↓reduceDIte]
    split <;> grind
  · grind

/-- Expose the defined and poisoned alternatives before an unknown scalar
would block reduction of a subsequent store. A failure can be deferred
only when the binary semantics itself supplies this equality. -/
theorem defer {f name op flags bits lhs rhs rest a z}
    (pc : (s.cpus c).control = .running f)
    (body : f.block.body = ⟨name, .binop op flags bits lhs rhs⟩ :: rest)
    (_flagged : flags.nsw || flags.nuw)
    (left : evalScalar f.rt bits lhs = some (.word a))
    (right : evalScalar f.rt bits rhs = some (.word z))
    (width : (bits == 0) = false)
    (total : evalBinary op flags bits (.word a) (.word z) =
      some (((evalBinop op flags bits a z).map Scalar.word).getD .poison))
    (tail : ∀ v, evalBinop op flags bits a z = v →
      Returns p d b c fuel (setControl (p := DMA.platform p d) s c
        (resume f rest (f.rt.bindResult name ((v.map Scalar.word).getD .poison))))
        (fun tr => post (.tau :: tr))) :
    Returns p d b c (fuel + 1) s post := by
  refine silent pc (by simp [pc, operand, body]) (by simp [supported, body]) ?_ (tail _ rfl)
  simp [next, internal, applyInstr, body, width, left, right, total]

/-- When both choices are words the selection stays within one word.
Other cases still require the selected arm to succeed through the evaluator. -/
theorem selectWord {f name cond ty yes no rest test a z}
    (pc : (s.cpus c).control = .running f)
    (body : f.block.body = ⟨name, .select cond ty yes no⟩ :: rest)
    (guardVal : evalScalar f.rt 1 cond = some (.word test))
    (left : evalScalar f.rt ty.bits yes = some (.word a))
    (right : evalScalar f.rt ty.bits no = some (.word z))
    (tail : Returns p d b c fuel (setControl (p := DMA.platform p d) s c
      (resume f rest (f.rt.bindResult name (.word (if test != 0 then a else z)))))
      (fun tr => post (.tau :: tr))) :
    Returns p d b c (fuel + 1) s post := by
  refine silent pc (by simp [pc, operand, body]) (by simp [supported, body]) ?_ tail
  by_cases h : test = 0 <;> simp [next, internal, applyInstr, body, guardVal, h, left, right]

def Follow (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) (fuel : Nat)
    (s : System p d) (post : Post p d) (f : Frame) (dest : String) : Prop :=
  ∃ blk, f.fn.blocks.find? (fun a => a.label == dest) = some blk ∧
    Returns p d b c fuel (setControl (p := DMA.platform p d) s c
      (.running ⟨f.fn, blk, f.rt.arrive f.block.label⟩)) (fun tr => post (.tau :: tr))

theorem jump {f dest} (pc : (s.cpus c).control = .running f) (empty : f.block.body = [])
    (localOk : localTerm f.block.term = true)
    (exit : finish f.rt f.fn.ret f.block.term = some (.jump dest))
    (tail : Follow p d b c fuel s post f dest) :
    Returns p d b c (fuel + 1) s post := by
  obtain ⟨blk, found, spec⟩ := tail
  have idle : operand b (s.cpus c).control = none := by simp [pc, operand, empty]
  have step : next (Hardware.resolve (p := p) (d := d) b s c) f =
      .tau (.running ⟨f.fn, blk, f.rt.arrive f.block.label⟩) := by
    simp [next, empty, localOk, exit, found]
  exact silent pc idle (by simp [supported, empty]) step spec

theorem branch {f t e} {test : Bool}
    (yes : test = true → Follow p d b c fuel s post f t)
    (no : test = false → Follow p d b c fuel s post f e) :
    Follow p d b c fuel s post f (if test then t else e) := by
  cases test <;> simp_all

theorem dispatch {f w fallback} {hd : Case} {rest : List Case}
    (yes : (mask 64 hd.value == w) = true → Follow p d b c fuel s post f hd.target)
    (no : (mask 64 hd.value == w) = false → Follow p d b c fuel s post f
      (((rest.find? fun a => mask 64 a.value == w).map Case.target).getD fallback)) :
    Follow p d b c fuel s post f
      ((((hd :: rest).find? fun a => mask 64 a.value == w).map Case.target).getD fallback) := by
  cases h : mask 64 hd.value == w
  · simpa only [List.find?, h] using no h
  · simpa only [List.find?, h, Option.map_some, Option.getD_some] using yes h

theorem target {f : Frame} {dest blk} (found : f.fn.blocks.find? (fun a => a.label == dest) = some blk)
    (tail : Returns p d b c fuel (setControl (p := DMA.platform p d) s c
      (.running ⟨f.fn, blk, f.rt.arrive f.block.label⟩)) (fun tr => post (.tau :: tr))) :
    Follow p d b c fuel s post f dest := ⟨blk, found, tail⟩

private theorem decodeBytes (mem : PhysicalMemory) (pa : PhysAddr) (w : Nat) (x : Nat)
    (bytes : ∀ i, i < w → (mem (pa.toNat + i).toUInt64).toNat = x / 2^(8*i) % 256) :
    (List.range w).foldl (fun acc i =>
      acc + (mem (pa.toNat + i).toUInt64).toNat * 2^(8*i)) 0 = x % 2^(8*w) := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (fun i hi => bytes i (by omega)), bytes w (by omega), Nat.mul_succ, Nat.pow_add,
        Nat.mod_mul (a := 2^(8*w)) (b := 2^8), Nat.mul_comm (x / 2^(8*w) % 256)]

/-- Check the byte representation of a symbolic word before expanding
the read into a sum of shifted terms. The routing check separately
excludes wrapping or split transactions. -/
theorem loadWord (w : Nat) (x : BitVec (8*w)) (mem : PhysicalMemory) (pa : PhysAddr)
    (size : w ≤ 8)
    (bytes : ∀ i, i < w → (mem (pa.toNat + i).toUInt64).toNat = x.toNat / 2^(8*i) % 256) :
    Scalar.word (maskU (8*w) (DMA.readLE mem pa w).toNat) = .word x.toNat := by
  have bound : x.toNat < 2^64 :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  unfold DMA.readLE
  rw [decodeBytes mem pa w _ bytes, Nat.mod_eq_of_lt x.isLt]
  simp [maskU, Nat.toUInt64, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt x.isLt]

/-- Replay the machine path up to symbolic decisions. Split control before
looking up the successor, leaving the trace and memory postcondition to solve. -/
macro "llvm_ram" : tactic => `(tactic|
  (repeat' first
     | contradiction
     | refine stop (by rfl) ?_
     | refine jump (by rfl) (by rfl) (by rfl) (by rfl) ?_
     | refine target (by rfl) ?_
     | refine branch ?_ ?_ <;> intro guardEq
     | refine dispatch ?_ ?_ <;> intro guardEq
     | refine defer (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
         (by first
           | rfl
           | simp only [evalBinary]
             split <;> simp_all only [Option.map_some, Option.map_none, Option.getD_some,
               Option.getD_none]) ?_
       intro value evalEq
       cases value
     | refine selectWord (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
     | refine advance (by rfl) (by rfl) ?_
       intro state
   all_goals try solve
     | refine loadWord _ _ _ _ (by decide) ?_
       intro i hi
       try simp [typeSize, layout, layoutAux, tyDepth] at hi
       dsimp +zetaDelta only [Effect.setControl, DMA.store]
       simp (disch := omega) [Nat.toUInt64, UInt64.lt_iff_toNat_lt, Nat.mod_eq_of_lt,
         ite_eq_left, ite_eq_right] <;> rfl
   all_goals try simp [mask, maskU] at *
   all_goals try simp_all only [Option.isNone_none, Option.isNone_some]
   all_goals try dsimp +zetaDelta only [Effect.setControl, DMA.store]
   all_goals try simp [DMA.writeLE, DMA.readLE, DMA.mark, typeSize, layout, layoutAux,
     tyDepth, mask, maskU, Word, Bits, Ty.bits, List.range_succ] at *
   all_goals try simp (disch := omega) only [Nat.mod_eq_of_lt, ite_eq_left, ite_eq_right] at *
   all_goals try simp only [ite_true, ite_false, ← BitVec.toNat_xor, ← BitVec.toNat_or, ← BitVec.toNat_and]
   all_goals try simp (disch := omega) only [Nat.mod_eq_of_lt]
   all_goals first | rfl | (solve | simp) | omega | skip))

end Klean.Llvm.Symbolic.Ram
