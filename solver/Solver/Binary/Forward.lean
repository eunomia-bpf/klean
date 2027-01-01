import Solver.Binary

/-! Byte values after a forward string transfer. Natural endpoints may equal
2^64, but every accessed byte must have a representable address. -/
namespace Solver.Binary.Transfer.Forward
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

abbrev addr := BitVec.ofNat 64

private theorem distinct {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (ne : a ≠ b) :
    addr a ≠ addr b := by
  intro h
  apply ne
  simpa only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    using congrArg BitVec.toNat h

private theorem outside_store (m : Mem) (v : Val) (d n q : Nat) (endD : d+n ≤ 2^64)
    (hq : q < 2^64) (out : q < d ∨ d+n ≤ q) :
    (m.writeN (addr d) v n).read (addr q) = m.read (addr q) := by
  induction n generalizing m v d with
  | zero => rfl
  | succ n ih =>
    rw [Mem.writeN, show addr d + 1 = addr (d+1) from (BitVec.ofNat_add d 1).symm,
      ih _ _ _ (by omega) (by omega), Mem.read_write_ne _ _ _ _ (distinct hq (by omega) (by omega))]

private theorem store_byte (m : Mem) (v : Val) (d n j : Nat) (endD : d+n ≤ 2^64)
    (hj : j < n) :
    (m.writeN (addr d) v n).read (addr (d+j)) = (v >>> (8*j)).setWidth 8 := by
  induction n generalizing m v d j with
  | zero => omega
  | succ n ih =>
    rw [Mem.writeN, show addr d + 1 = addr (d+1) from (BitVec.ofNat_add d 1).symm]
    cases j with
    | zero =>
      rw [outside_store _ _ _ _ _ (by omega) (by omega) (by omega)]
      simp
    | succ j =>
      rw [show d+j.succ = d+1+j by omega, ih _ _ _ j (by omega) (by omega),
        ← BitVec.shiftRight_add, show 8+8*j = 8*j.succ by omega]

private theorem load_byte (m : Mem) (s n j : Nat) (hn : n ≤ 8) (hj : j < n) :
    ((m.readN (addr s) n) >>> (8*j)).setWidth 8 = m.read (addr (s+j)) := by
  induction n generalizing s j with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, show addr s + 1 = addr (s+1) from (BitVec.ofNat_add s 1).symm]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases j with
    | zero => simp [hi, show i < 64 by omega]
    | succ j =>
      rw [show s+j.succ = s+1+j by omega, ← ih (s+1) j (by omega) (by omega),
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      simp [hi, show 8*j.succ+i < 64 by omega, show ¬8*j.succ+i < 8 by omega,
        BitVec.getLsbD_of_ge (m.read (addr s)) (8*j.succ+i) (by omega),
        show 8*j.succ+i-8 = 8*j+i by omega]

/-- A forward copy may overlap when the destination starts no higher
than the source. A fill imposes no condition on the source register. -/
def Safe (k : Kind) (d s bytes : Nat) : Prop :=
  d + bytes ≤ 2^64 ∧ (k = .copy → s + bytes ≤ 2^64 ∧ (d ≤ s ∨ s + bytes ≤ d))

/-- The fill pattern is the little-endian low element of the accumulator.
Copy reads are from the initial memory even in the overlapping case. -/
def Bytes (k : Kind) (sz : Size) (v : Val) (d s n : Nat) (m z : Mem) : Prop :=
  (∀ j, j < n * sz.bytes → z.read (addr (d+j)) =
    match k with
    | .copy => m.read (addr (s+j))
    | .fill => (v >>> (8 * (j % sz.bytes))).setWidth 8) ∧
  ∀ q : Val, q.toNat < d ∨ d + n * sz.bytes ≤ q.toNat → z.read q = m.read q

theorem bytes (n : Nat) (p : Plan) (m : Mem) (d s : Nat)
    (df : p.back = false) (dst : p.dst = addr d) (src : p.kind = .copy → p.src = addr s)
    (safe : Safe p.kind d s (n * p.size.bytes)) :
    Bytes p.kind p.size p.value d s n m (run n p m) := by
  induction n generalizing p m d s with
  | zero => simp [Bytes, run]
  | succ n ih =>
    obtain ⟨endD, copy⟩ := safe
    rw [Nat.succ_mul] at endD copy
    have endFirst : d + p.size.bytes ≤ 2^64 := by omega
    have step := ih p.next (p.put m m) (d+p.size.bytes) (s+p.size.bytes) df
      (by simp [Plan.next, df, dst, addr, BitVec.ofNat_add])
      (fun h => by
        change p.kind = .copy at h
        simp [Plan.next, df, h, src h, addr, BitVec.ofNat_add])
      (by
        change Safe p.kind _ _ (n * p.size.bytes)
        refine ⟨by omega, fun h => ?_⟩
        obtain ⟨_, _⟩ := copy h
        omega)
    change Bytes p.kind p.size p.value _ _ _ _ _ at step
    rw [run]
    unfold Bytes
    rw [Nat.succ_mul]
    constructor
    · intro j hj
      by_cases first : j < p.size.bytes
      · rw [step.2 _ (by
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact .inl (by omega))]
        unfold Plan.put Mem.writeSize
        rw [dst, store_byte _ _ _ _ _ endFirst first]
        cases h : p.kind with
        | copy =>
          rw [src h]
          exact load_byte m s p.size.bytes j (by cases p.size <;> decide) first
        | fill => simp [Nat.mod_eq_of_lt first]
      · let t := j - p.size.bytes
        have shift : j = p.size.bytes + t := by unfold t; omega
        rw [shift, ← Nat.add_assoc, step.1 t (by omega)]
        cases h : p.kind with
        | fill => simp [Nat.add_mod_left]
        | copy =>
          obtain ⟨endS, order⟩ := copy h
          rw [← Nat.add_assoc]
          unfold Plan.put Mem.writeSize
          rw [dst]
          exact outside_store _ _ _ _ _ endFirst (by omega) (by omega)
    · intro q out
      rw [step.2 q (by omega)]
      unfold Plan.put Mem.writeSize
      rw [dst]
      rw [← show addr q.toNat = q by simp [addr]]
      exact outside_store _ _ _ _ _ endFirst q.isLt (by omega)

/-- Execution starts at the string instruction. REP accepts zero iterations.
A counted loop starts with a positive counter and a canonical back edge. -/
def Executes (code : List Slice) (pc : Val) (k : Kind) (sz : Size)
    (count : State → Val) (steps : Nat → Nat) (exit : Val) (enabled : State → Prop) : Prop :=
  ∀ (p : Platform) (u : MachineState (platform p)) (i : CpuId) (a : State),
    Bound code u.memory → (u.cpus i).arch = a → a.isa.rip = pc →
    a.isa.stopped = false → enabled a → a.isa.flags.df = false →
    let n := (count a).toNat
    let d := (a.isa.regs.get .rdi).toNat
    let s := (a.isa.regs.get .rsi).toNat
    Safe k d s (n * sz.bytes) →
    ∃ t, Steps (machine p (fromBytes code)) u (List.replicate (steps n) .tau) t ∧
      let z : State := (t.cpus i).arch
      count z = 0 ∧ z.isa.rip = exit ∧
      Bytes k sz (a.isa.getReg sz .rax) d s n a.isa.mem z.isa.mem

def Verified (code : List Slice) (pc : Val) : Family → Prop
  | .repeated k sz len => Executes code pc k sz (fun a => a.isa.regs.get .rcx)
      (· + 1) (pc + BitVec.ofNat 64 len) (fun _ => True)
  | .counted l => Executes code pc l.kind l.size l.count (· * 3) (l.exitPC pc)
      (fun a => canonical pc = true ∧ 0 < (l.count a).toNat)
  | _ => False

private theorem execute {code : List Slice} {g : Graph} {pc : Val}
    {k : Kind} {sz : Size} {count : State → Val} {steps : Nat → Nat}
    {exit : Val} {enabled : State → Prop}
    (ok : lift code = some g)
    (path : ∀ i (a : State), a.isa.rip = pc → a.isa.stopped = false → enabled a →
      let n := (count a).toNat
      ∃ z, Path g i a (List.replicate (steps n) .tau) z ∧
        z.isa.mem = run n (plan k sz a.isa) a.isa.mem ∧ count z = 0 ∧ z.isa.rip = exit) :
    Executes code pc k sz count steps exit enabled := by
  intro p u i a bound start rip live en df n d s safe
  obtain ⟨z, h, mem, empty, last⟩ := path i a rip live en
  obtain ⟨t, runStep, cpu⟩ := h.steps ok u bound start
  refine ⟨t, runStep, ?_⟩
  rw [cpu]
  refine ⟨empty, last, ?_⟩
  rw [mem]
  exact bytes n (plan k sz a.isa) a.isa.mem d s df
    (by simp [plan, d, addr]) (fun _ => by simp [plan, s, addr]) safe

def isTransfer : Family → Bool
  | .repeated .. | .counted .. => true
  | _ => false

theorem verified {pc : Nat} {xs : Chunks} {f : Family}
    (ok : summarize pc xs = some f)
    (transfer : isTransfer f = true) :
    Verified (layout pc xs) (addr pc) f := by
  obtain ⟨valid, lifted⟩ := summarize_sound ok
  have summary := Family.sound valid (addr pc)
  cases f with
  | repeated k sz len =>
    rw [Verified]
    apply execute lifted
    intro i a rip live _
    simpa only [rip] using summary i a rip live
  | counted l =>
    rw [Verified]
    apply execute lifted
    intro i a rip live en
    obtain ⟨canon, pos⟩ := en
    have h := summary i a rip live (rip.symm ▸ canon) ((l.count a).toNat - 1)
      (by omega)
    rwa [Nat.sub_add_cancel pos, rip] at h
  | _ => contradiction

open Solver.Machine.Image Artifact

def Linked (file : File) (pc : Nat) (xs : Chunks) (f : Family) : Prop :=
  Installed file pc xs ∧ Verified (layout pc xs) (addr pc) f

theorem linked {file : File} {img : Image} {r : Mapping} {pc : Nat} {xs : Chunks} {f : Family}
    (parsed : parse file.bytes false = some img) (valid : r.ok file)
    (mem : r.segment file ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + xs.flatten.length ≤ r.base + r.len)
    (raw : file.slice (r.off + (pc-r.base)) xs.flatten.length = xs.flatten)
    (proof : Verified (layout pc xs) (addr pc) f) : Linked file pc xs f :=
  ⟨installed parsed valid mem extent raw rfl, proof⟩

end Solver.Binary.Transfer.Forward
