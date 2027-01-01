import Solver.Llvm.Symbolic

/-!
Check an SSA prefix up to a shared store. Split symbolic payloads where
poison would block the next transfer. Keep the address and the rest of
the block available for translated execution.
-/
namespace Klean.Llvm.Symbolic.Store
open Solver.Core Solver.Machine Effect Effect.Hardware

/-- Inspect private bytes and the exact payload before width masking. -/
def Payload (r : Rt) (body : List Stmt) (bits : Bits) (value : Val)
    (post : Rt → Scalar → Prop) : Prop :=
  body.all supported = true ∧ ∃ t x, runInternal r body = some t ∧
    evalScalar t bits value = some x ∧ post t x

variable {r : Rt} {bits : Bits} {value : Val} {post : Rt → Scalar → Prop}
  {body : List Stmt}

def beforeStore (st : Stmt) : Bool :=
  match st.body with
  | .store .. => false
  | _ => true

/-- Locate the first store in a block without naming a register or position. -/
def check (r : Rt) (code : List Stmt) (post : Bits → Rt → Scalar → Prop) : Prop :=
  match code.dropWhile beforeStore with
  | ⟨none, .store (.i w) _ a _⟩ :: _ =>
      Payload r (code.takeWhile beforeStore) w a (post w)
  | _ => False

theorem check_sound {code : List Stmt} {spec : Bits → Rt → Scalar → Prop}
    (h : check r code spec) :
    ∃ body w ptr a align rest,
      code = body ++ ⟨none, .store (.i w) ptr a align⟩ :: rest ∧
      Payload r body w a (spec w) := by
  unfold check at h
  split at h
  · rename_i w ptr a align rest eq
    exact ⟨_, w, ptr, a, align, rest, by rw [← eq, List.takeWhile_append_dropWhile], h⟩
  · contradiction

theorem done {x} (read : evalScalar r bits value = some x) (ok : post r x) :
    Payload r [] bits value post := ⟨rfl, r, x, rfl, read, ok⟩

theorem advance {st : Stmt} {t : Rt} (ok : supported st = true)
    (localStep : internal r st.body = true) (step : applyInstr r st.result st.body = some t)
    (tail : Payload t body bits value post) :
    Payload r (st :: body) bits value post := by
  obtain ⟨allowed, u, x, run, read, spec⟩ := tail
  exact ⟨by simp [ok, allowed], u, x, by simp [runInternal, localStep, guard, step, run], read, spec⟩

def flagged : Instr → Bool
  | .zext _ _ _ nneg => nneg
  | .trunc _ _ _ fl => fl.nuw || fl.nsw
  | .binop _ fl .. => fl.nsw || fl.nuw || fl.disjoint || fl.exact
  | _ => false

/-- Split the scalar itself. The equality to the actual instruction result
prevents an immediate fault from being used as a deferred failure. -/
theorem splitValue {name instr x}
    (_flag : flagged instr = true)
    (ok : supported ⟨name, instr⟩ = true) (localStep : internal r instr = true)
    (step : applyInstr r name instr = some (r.bindResult name x))
    (poison : x = .poison → Payload (r.bindResult name .poison) body bits value post)
    (word : ∀ y, x = .word y → Payload (r.bindResult name (.word y)) body bits value post) :
    Payload r (⟨name, instr⟩ :: body) bits value post := by
  apply advance ok localStep step
  cases x with
  | poison => exact poison rfl
  | word y => exact word y rfl

/-- Expose the value of a binary operation before stepping past its
binding. Only operations proved total on these operands can use this rule. -/
theorem binary {name op fl w a b x y}
    (flag : flagged (.binop op fl w a b) = true)
    (width : (w == 0) = false)
    (left : evalScalar r w a = some (.word x))
    (right : evalScalar r w b = some (.word y))
    (total : evalBinary op fl w (.word x) (.word y) =
      some (((evalBinop op fl w x y).map Scalar.word).getD .poison))
    (poison : evalBinop op fl w x y = none →
      Payload (r.bindResult name .poison) body bits value post)
    (word : ∀ z, evalBinop op fl w x y = some z →
      Payload (r.bindResult name (.word z)) body bits value post) :
    Payload r (⟨name, .binop op fl w a b⟩ :: body) bits value post := by
  refine splitValue (x := ((evalBinop op fl w x y).map Scalar.word).getD .poison)
    flag rfl rfl (by simp [applyInstr, width, left, right, total]) ?_ ?_
  · cases h : evalBinop op fl w x y <;> simp
    exact poison h
  · intro z
    cases h : evalBinop op fl w x y <;> simp
    rintro rfl
    exact word _ h

theorem signed_operand {w : Nat} (x : BitVec w) :
    signedOf w (maskU w x.toNat) = x.toInt := by
  simp [maskU, signedOf, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, ← Nat.not_lt]

/-- Disjoint field masks justify the promise independently of both inputs. -/
theorem masked_disjoint (x y a b : Nat) (h : a &&& b = 0) :
    (x &&& a) &&& (y &&& b) = 0 := by
  rw [Nat.and_assoc, ← Nat.and_assoc a, Nat.and_comm a y, Nat.and_assoc y, h]
  simp

theorem masked_lt (x a bound : Nat) (h : a < bound) : x &&& a < bound :=
  Nat.lt_of_le_of_lt Nat.and_le_right h

/-- Separate deferred failures before reducing uses, including freeze.
A shared access or immediate fault leaves an unsolved obligation. -/
macro "llvm_payload" : tactic => `(tactic|
  (repeat' first
     | contradiction
     | refine binary (by rfl) (by rfl) (by rfl) (by rfl)
         (by rfl) ?_ ?_ <;> intros
     | refine splitValue (by rfl) (by rfl) (by rfl) (by rfl) ?_ ?_ <;> intros
     | refine advance (by rfl) (by rfl) (by rfl) ?_
     | refine done (by rfl) ?_
   all_goals try simp only [deferred.eq_1, evalBinop, signed_operand] at *
   all_goals try simp [evalZext, evalTrunc, Scalar.freeze, Scalar.map,
     Scalar.concrete, BitVec.toNat_ofNat, mask, maskU, signedOf, Ty.bits, Word, Bits, BitVec.toNat_or,
     BitVec.toNat_and, BitVec.toNat_xor, BitVec.toNat_add,
     BitVec.msb_eq_decide] at *
   all_goals try simp (disch := omega) [entryState, Rt.arrive, Rt.bindResult, Rt.set, Nat.mod_eq_of_lt,
     ite_eq_left, ite_eq_right] at *
   all_goals try simp (disch := first | decide | apply masked_lt <;> decide)
     only [Nat.mod_eq_of_lt, masked_disjoint, masked_lt, ← Nat.not_lt] at *
   all_goals try simp only [Nat.or_comm] at *
   all_goals repeat' first | split at * | simp_all (disch := omega) [ite_eq_left, ite_eq_right]
   all_goals first | rfl | (solve | simp_all) | omega | grind | skip))

/-- Move a certified prefix across a raw hardware trace. Recheck the
actual operand against the resulting TLB before allowing the bus issue.
The trace can contain invalidations, DMA completions and interrupt raises.
Private allocation identity and physical device refinement remain external. -/
theorem publish {p : Platform} {d : DeviceSpec} {b : Binding} {c dev pa} {reg : Register}
    {s u : System p d} {tr} {f : Frame} {ptr align rest}
    (pc : (s.cpus c).control = resume f
      (body ++ ⟨none, .store (.i bits) ptr value align⟩ :: rest) f.rt)
    (cert : Payload f.rt body bits value post)
    (run : Steps (DMA.machine (Effect.platform p) d) s tr u)
    (route : ∀ t x, runInternal f.rt body = some t → post t x → ∃ v, access b.locate t (.i bits) ptr =
        some (v, typeSize (.i bits)) ∧
      MMU.hitRange (u.cpus c).tlb v pa (typeSize (.i bits)) = true ∧
      ∀ i, i < typeSize (.i bits) → b.decode (pa.toNat + i).toUInt64 = some dev)
    (found : d.addressMap.find? (fun a =>
      a.address == pa && a.space == .mmio && a.width == typeSize (.i bits)) = some reg)
    (posted : reg.posted = true) :
    ∃ t x l z, post t x ∧
      Steps (Hardware.machine p d b) s (List.replicate body.length .tau ++ tr ++ [l]) z ∧
      Steps (Hardware.machine p d b) s (tr ++ List.replicate body.length .tau ++ [l]) z ∧
      z.devices = u.devices ∧ z.iommu = u.iommu ∧ z.memory = u.memory ∧
      match x with
      | .poison => l = .vis (.fault c "unsupported poison MMIO") ∧
          z.bus = u.bus ∧ (z.cpus c).control = .faulted "unsupported poison MMIO"
      | .word w =>
          let y := (maskU bits w).toUInt64
          l = .vis (.mmioWrite c dev pa (typeSize (.i bits)) y) ∧
          z.bus dev = u.bus dev ++ [(reg, y)] ∧ (z.cpus c).control = resume f rest t := by
  obtain ⟨_, t, x, checked, read, spec⟩ := cert
  let tail : List Stmt := ⟨none, .store (.i bits) ptr value align⟩ :: rest
  let g : Frame := { f with rt := t, block := { f.block with body := tail } }
  let m := setControl (p := DMA.platform p d) u c (.running g)
  obtain ⟨before, after⟩ := internal_commutes (p := p) (d := d) b c f body tail pc checked run
  have atStore : (m.cpus c).control = .running g := by simp [m, setControl]
  obtain ⟨v, addr, hit, decode⟩ := route t x checked spec
  have ready : routed (p := p) (d := d) b m c pa (typeSize (.i bits)) (some dev) = true := by
    simp only [routed, atStore, operand, g, tail, addr]
    simp only [m, setControl, eq_self, ↓reduceIte, hit, beq_self_eq_true, Bool.true_and,
      List.all_eq_true, List.mem_range, beq_iff_eq]
    exact decode
  cases x with
  | poison =>
    have step := poison_mmio (p := p) (d := d) (f := g) (bits := bits) (align := align)
      (ptr := ptr) (value := value) (rest := rest) atStore rfl read ready
    exact ⟨t, .poison, _, _, spec, before.trans (.single step), after.trans (.single step),
      rfl, rfl, rfl, rfl, rfl, by simp [setControl]⟩
  | word w =>
    have width := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at width
    have fit : reg.fits (maskU bits w).toUInt64 = true := by
      simp only [MMU.hitRange, Bool.and_eq_true, decide_eq_true_eq] at hit
      simp only [Register.fits, width.2, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hit.1.1.1.1, hit.1.1.1.2⟩, masked_store_fits bits w⟩
    obtain ⟨z, step, queue, banks, dma, ram, cont⟩ :=
      posted_store (p := p) (d := d) (f := g) (bits := bits) (align := align)
        (ptr := ptr) (value := value) (rest := rest) atStore rfl read ready found fit posted
    exact ⟨t, .word w, _, z, spec, before.trans (.single step), after.trans (.single step),
      banks, dma, ram, rfl, queue, cont⟩

end Klean.Llvm.Symbolic.Store
