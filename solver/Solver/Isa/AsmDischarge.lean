import Solver.Isa.Arm
import Solver.Isa.X86

/-! Single-core instruction contracts for inline assembly and emitted code. -/
namespace Klean.Isa.IsaDischarge

open _root_.X86

/-- Successful execution on every live input. The effect specifies the whole
state, including flags, PC and the stream of undefined bits. -/
def x86 (code : List Instr) (effect : Cpu → Cpu) : Prop :=
  ∀ s, s.stopped = false →
    _root_.X86.run code s = effect s ∧ (effect s).stopped = false

theorem x86_one {i : Instr} {effect : Cpu → Cpu}
    (h : ∀ s, s.stopped = false →
      _root_.X86.step i s = effect s ∧ (effect s).stopped = false) :
    x86 [i] effect := h

theorem x86_append {p q : List Instr} {f g : Cpu → Cpu}
    (hp : x86 p f) (hq : x86 q g) : x86 (p ++ q) (g ∘ f) := by
  intro s hs
  obtain ⟨ep, hf⟩ := hp s hs
  rw [X86.run_append, ep]
  exact hq _ hf

theorem emptyMemoryClobber : x86 [] id := fun _ h => ⟨rfl, h⟩

/-- One decoded `nop` advances only RIP by its encoded length. -/
theorem nop_one : x86 [⟨.nop none, 1⟩] fun s => s.setRip (s.rip + 1) := by
  apply x86_one
  intro s h
  exact ⟨by simp [_root_.X86.step, h], h⟩

/-- A run of `nop`s of any length advances only RIP, by the total length.
Memory, registers and flags are unchanged; the length is a premise, never
a constant baked into the family. -/
theorem nopRun (n : Nat) :
    x86 (List.replicate n (⟨.nop none, 1⟩ : _root_.X86.Instr))
      fun s => s.setRip (s.rip + BitVec.ofNat 64 n) := by
  induction n with
  | zero =>
      intro s hs
      exact ⟨by simp only [List.replicate_zero, _root_.X86.run_nil, BitVec.add_zero]; rfl, hs⟩
  | succ n ih =>
      intro s hs
      rw [List.replicate_succ', Klean.Isa.X86.run_append]
      have h1 := ih s hs
      rw [h1.1]
      have h2 := nop_one _ h1.2
      rw [h2.1]
      refine ⟨?_, h2.2⟩
      simp only [Cpu.setRip_rip]
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      cases s <;> simp [Cpu.setRip]

/-- Decode the exact word. A successful decode alone does not exclude an
unsupported opcode, so the result must remain error-free as well. -/
def arm64 (word : BitVec 32) (effect : ArmState → ArmState) : Prop :=
  match decode_raw_inst word with
  | none => False
  | some i => ∀ s, read_err s = StateError.None →
      exec_inst i s = effect s ∧ read_err (effect s) = StateError.None

theorem arm64_step {word : BitVec 32} {effect : ArmState → ArmState}
    (proof : arm64 word effect) (s : ArmState) (live : read_err s = StateError.None)
    (fetch : fetch_inst (read_pc s) s = some word) :
    stepi s = effect s ∧ read_err (effect s) = StateError.None := by
  unfold arm64 at proof
  cases hd : decode_raw_inst word with
  | none => rw [hd] at proof; contradiction
  | some i =>
    rw [hd] at proof
    rw [Arm.stepi_decode live fetch hd]
    exact proof s live

/-- RIP-relative LEA adds the signed displacement to the following PC.
The decoded displacement is already sign-extended to register width. -/
theorem ripLea (dst : GPR) (disp : Val) (len : Nat) :
    x86 [⟨.lea .q dst { ripRel := true, disp := disp }, len⟩] fun s =>
      let next := s.rip + BitVec.ofNat 64 len
      (s.setReg .q dst (next + disp)).setRip next := by
  apply x86_one
  intro s h
  exact ⟨by simp [step, h, Ea.offset], h⟩

/-- Displacement-only GS references, with the decoder's extended displacement. -/
def gs (d : Val) : Operand := .mem { seg := some .gs, disp := d }

/-- Unary and register-source arithmetic on a memory operand. -/
inductive Rmw where
  | inc | dec | add (r : GPR) | sub (r : GPR)
  | and (r : GPR) | or (r : GPR) | xor (r : GPR)

def Rmw.op (sz : Size) (dst : Operand) : Rmw → Op
  | .inc => .un .inc sz dst
  | .dec => .un .dec sz dst
  | .add r => .bin .add sz dst (.reg r)
  | .sub r => .bin .sub sz dst (.reg r)
  | .and r => .bin .and sz dst (.reg r)
  | .or r => .bin .or sz dst (.reg r)
  | .xor r => .bin .xor sz dst (.reg r)

/-- Logical operations consume one undefined AF bit. -/
def logicWrite (s : Cpu) (sz : Size) (a v : Val) : Cpu :=
  let (af, t) := s.undefBit
  let res := Value.trunc sz v
  (t.setFlags (Flags.logic sz res af s.flags)).writeMem sz a res

def Rmw.effect (sz : Size) (a : Val) (s : Cpu) (op : Rmw) : Cpu :=
  let v := s.readMem sz a
  match op with
  | .inc => (s.setFlags (Flags.inc sz v s.flags)).writeMem sz a (Flags.addResult sz v 1)
  | .dec => (s.setFlags (Flags.dec sz v s.flags)).writeMem sz a (Flags.subResult sz v 1)
  | .add r =>
    let b := s.getReg sz r
    (s.setFlags (Flags.add sz v b s.flags)).writeMem sz a (Flags.addResult sz v b)
  | .sub r =>
    let b := s.getReg sz r
    (s.setFlags (Flags.sub sz v b s.flags)).writeMem sz a (Flags.subResult sz v b)
  | .and r => logicWrite s sz a (v &&& s.getReg sz r)
  | .or r => logicWrite s sz a (v ||| s.getReg sz r)
  | .xor r => logicWrite s sz a (v ^^^ s.getReg sz r)

def locked (base : GPR) : Operand := .mem { base := some base, lock := true }

section
attribute [local simp] Cpu.readOperand Cpu.writeOperand Ea.addr Ea.offset
  wellFormed2 Operand.isMem Operand.isImm Cpu.setFlags Cpu.setRip Cpu.advance

/-- Sequential effects only. LOCK legality is checked by step before execution.
Inter-core ordering requires a separate trust assumption. -/
theorem x86LockRmw (op : Rmw) (sz : Size) (base : GPR) (len : Nat) :
    x86 [⟨op.op sz (locked base), len⟩] fun s =>
      (op.effect sz (s.regs.get base) s).advance len := by
  apply x86_one
  intro s h
  cases op <;> refine ⟨?_, h⟩ <;>
    simp [step, h, Rmw.op, locked, Rmw.effect, logicWrite] <;> rfl

theorem gsRmw (op : Rmw) (sz : Size) (d : Val) (len : Nat) :
    x86 [⟨op.op sz (gs d), len⟩] fun s =>
      (op.effect sz (s.gsBase + d) s).advance len := by
  apply x86_one
  intro s h
  cases op <;> refine ⟨?_, h⟩ <;>
    simp [step, h, Rmw.op, gs, Rmw.effect, logicWrite] <;> rfl

theorem preemptInc (sz : Size) (d : Val) (len : Nat) :
    x86 [⟨.un .inc sz (gs d), len⟩] fun s =>
      (Rmw.inc.effect sz (s.gsBase + d) s).advance len := gsRmw .inc sz d len

theorem preemptDec (sz : Size) (d : Val) (len : Nat) :
    x86 [⟨.un .dec sz (gs d), len⟩] fun s =>
      (Rmw.dec.effect sz (s.gsBase + d) s).advance len := gsRmw .dec sz d len

theorem preemptAdd (sz : Size) (d : Val) (r : GPR) (len : Nat) :
    x86 [⟨.bin .add sz (gs d) (.reg r), len⟩] fun s =>
      ((Rmw.add r).effect sz (s.gsBase + d) s).advance len := gsRmw (.add r) sz d len

theorem preemptSub (sz : Size) (d : Val) (r : GPR) (len : Nat) :
    x86 [⟨.bin .sub sz (gs d) (.reg r), len⟩] fun s =>
      ((Rmw.sub r).effect sz (s.gsBase + d) s).advance len := gsRmw (.sub r) sz d len

theorem gsAddImm (sz : Size) (d imm : Val) (len : Nat) :
    x86 [⟨.bin .add sz (gs d) (.imm imm), len⟩] fun s =>
      let a := s.gsBase + d
      let v := s.readMem sz a
      let b := Value.trunc sz imm
      ((s.setFlags (Flags.add sz v b s.flags)).writeMem sz a
        (Flags.addResult sz v b)).advance len := by
  apply x86_one
  intro s h
  exact ⟨by simp [step, h, gs], h⟩

theorem gsSubImm (sz : Size) (d imm : Val) (len : Nat) :
    x86 [⟨.bin .sub sz (gs d) (.imm imm), len⟩] fun s =>
      let a := s.gsBase + d
      let v := s.readMem sz a
      let b := Value.trunc sz imm
      ((s.setFlags (Flags.sub sz v b s.flags)).writeMem sz a
        (Flags.subResult sz v b)).advance len := by
  apply x86_one
  intro s h
  exact ⟨by simp [step, h, gs], h⟩

/-- A displacement-only load uses the selected segment base on every live
input. The decoder has already sign-extended the displacement. -/
theorem segmentRead (seg : Seg) (sz : Size) (d : Val) (r : GPR) (len : Nat) :
    x86 [⟨.mov sz (.reg r) (.mem { seg := some seg, disp := d }), len⟩] fun s =>
      (s.setReg sz r (s.readMem sz (s.segBase (some seg) + d))).advance len := by
  apply x86_one
  intro s h
  exact ⟨by simp [step, h], h⟩

theorem preemptRead (sz : Size) (d : Val) (r : GPR) (len : Nat) :
    x86 [⟨.mov sz (.reg r) (gs d), len⟩] fun s =>
      (s.setReg sz r (s.readMem sz (s.gsBase + d))).advance len :=
  segmentRead .gs sz d r len

/-- With distinct registers the write address is unchanged when XADD
returns the old memory value in src. -/
theorem x86LockXadd (sz : Size) (base src : GPR) (hne : src ≠ base) (len : Nat) :
    x86 [⟨.xadd sz (locked base) src, len⟩] fun s =>
      let a := s.regs.get base
      let v := s.readMem sz a
      let b := s.getReg sz src
      let t := (s.setFlags (Flags.add sz v b s.flags)).setReg sz src v
      (t.writeMem sz a (Flags.addResult sz v b)).advance len := by
  apply x86_one
  intro s h
  exact ⟨by simp [step, h, locked, Cpu.setReg, Regs.get_set_ne _ _ _ _ hne], h⟩

theorem x86LockCmpxchg (sz : Size) (base src : GPR) (len : Nat) :
    x86 [⟨.cmpxchg sz (locked base) src, len⟩] fun s =>
      let a := s.regs.get base
      let v := s.readMem sz a
      let acc := s.getReg sz .rax
      let t := s.setFlags (Flags.sub sz acc v s.flags)
      if Value.trunc sz acc == Value.trunc sz v then
        (t.writeMem sz a (s.getReg sz src)).advance len
      else (t.setReg sz .rax v).advance len := by
  apply x86_one
  intro s h
  constructor
  · simp [step, h, locked, Cpu.getReg]
  · dsimp only
    split <;> exact h

/-- A LOCK prefix on a read-only bit test fails the upstream legality check. -/
theorem illegalLockBt (base src : GPR) (len : Nat) (effect : Cpu → Cpu) :
    ¬ x86 [⟨.bit .bt .q (locked base) (.reg src), len⟩] effect := by
  intro h
  obtain ⟨eq, live⟩ := h default rfl
  have : true = false := (congrArg Cpu.stopped eq).trans live
  contradiction

theorem bswap (r : GPR) (len : Nat) :
    x86 [⟨.bswap .q r, len⟩] fun s =>
      (s.setReg .q r (Value.bswap .q (s.getReg .q r))).advance len := by
  apply x86_one
  intro s h
  exact ⟨by simp [step, h], h⟩

/-- BT and its modifying variants expose the old bit in CF and consume four
undefined flags. Register offsets wrap at the operand width. -/
def testBit (s : Cpu) (dst src : GPR) (k : BitKind) : Cpu :=
  let v := s.getReg .q dst
  let n := (s.getReg .q src).toNat % 64
  let mask := (1 : Val) <<< n
  let (pf, t) := s.undefBit
  let (af, t) := t.undefBit
  let (sf, t) := t.undefBit
  let (ofl, t) := t.undefBit
  let t := t.setFlags { s.flags with cf := v.getLsbD n, pf, af, sf, of := ofl }
  match k with
  | .bt => t
  | .bts => t.setReg .q dst (Value.trunc .q (v ||| mask))
  | .btr => t.setReg .q dst (Value.trunc .q (v &&& ~~~mask))
  | .btc => t.setReg .q dst (Value.trunc .q (v ^^^ mask))

theorem bitTest (k : BitKind) (dst src : GPR) (len : Nat) :
    x86 [⟨.bit k .q (.reg dst) (.reg src), len⟩] fun s =>
      (testBit s dst src k).advance len := by
  apply x86_one
  intro s h
  cases k <;> refine ⟨?_, h⟩ <;> simp only [step, h, Bool.false_eq_true, ite_false] <;> rfl

private theorem scan_live (rev : Bool) (dst : GPR) (v nr : Val) (s : Cpu)
    (h : s.stopped = false) : (bitScanStep rev .q dst v nr s).stopped = false := by
  simp only [bitScanStep, Cpu.stopped, Cpu.setFlags, Cpu.setRip, Cpu.setReg]
  split <;> simpa [Cpu.stopped] using h

theorem bsf (dst src : GPR) (len : Nat) :
    x86 [⟨.bitcnt .bsf .q dst (.reg src), len⟩] fun s =>
      bitScanStep false .q dst (s.getReg .q src) (s.advance len).rip s := by
  apply x86_one
  intro s h
  exact ⟨by simp only [step, h, Bool.false_eq_true, ite_false]; rfl, scan_live _ _ _ _ s h⟩

theorem bsr (dst src : GPR) (len : Nat) :
    x86 [⟨.bitcnt .bsr .q dst (.reg src), len⟩] fun s =>
      bitScanStep true .q dst (s.getReg .q src) (s.advance len).rip s := by
  apply x86_one
  intro s h
  exact ⟨by simp only [step, h, Bool.false_eq_true, ite_false]; rfl, scan_live _ _ _ _ s h⟩

theorem scanResult (rev : Bool) (dst : GPR) (v nr : Val) (s : Cpu) :
    let t := bitScanStep rev .q dst v nr s
    t.flags.zf = Value.isZero .q v ∧
    t.regs.get dst = if Value.isZero .q v then s.regs.get dst else
      BitVec.ofNat 64 (if rev then Value.bitScanReverse .q v else Value.bitScanForward .q v) := by
  simp only [bitScanStep, Cpu.setFlags]
  split <;> simp_all [Cpu.setReg, Flags.bitScan, Value.writeView]

end

/-! AArch64 words in architectural bit order. The examples use X0 as the
destination (or store data), X1 as the first operand and X2 for EOR. -/

/-- A decoded but unimplemented hint cannot be used as a NOP. -/
theorem armYieldUnsupported (f : ArmState → ArmState) : ¬ arm64 0xd503203f f := by
  intro proof
  obtain ⟨eq, live⟩ := proof ArmState.default (by unfold read_err r; rfl)
  rw [← eq] at live
  change read_err (write_err (.Unimplemented _) _) = StateError.None at live
  simp [state_simp_rules] at live

theorem armNop : arm64 0xd503201f fun s => write_pc (read_pc s + 4) s := by
  intro s h
  refine ⟨?_, by simpa [state_simp_rules] using h⟩
  rfl

theorem armAdd : arm64 0x91000420 fun s =>
    write_gpr_zr 64 0 (AddWithCarry (read_gpr 64 1 s) 1 0).1 (write_pc (read_pc s + 4) s) := by
  intro s h
  refine ⟨?_, by simpa [state_simp_rules] using h⟩
  rfl

theorem armEor : arm64 0xca020020 fun s =>
    write_gpr_zr 64 0 (read_gpr_zr 64 1 s ^^^ (read_gpr_zr 64 2 s <<< (0 : Nat)))
      (write_pc (read_pc s + 4) s) := by
  intro s h
  refine ⟨?_, by simpa [state_simp_rules] using h⟩
  rfl

theorem armRev : arm64 0xdac00c20 fun s =>
    let v := rev_vector 64 64 8 (read_gpr_zr 64 1 s)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    write_pc (read_pc (write_gpr_zr 64 0 v s) + 4) (write_gpr_zr 64 0 v s) := by
  intro s h
  refine ⟨?_, by simpa [state_simp_rules] using h⟩
  rfl

theorem armLdr : arm64 0xf9400020 fun s =>
    let data := read_mem_bytes 8 (read_gpr 64 1 s + 0) s
    write_pc (read_pc s + 4) (write_gpr_zr 64 0 data s) := by
  unfold arm64
  rw [show decode_raw_inst 0xf9400020 = some (.LDST (.Reg_unsigned_imm
    {size := 3, V := 0, opc := 1, imm12 := 0, Rn := 1, Rt := 0})) from rfl]
  intro s h
  refine ⟨?_, by simpa [state_simp_rules] using h⟩
  rfl

theorem armStr : arm64 0xf9000020 fun s =>
    write_pc (read_pc s + 4) (write_mem_bytes 8 (read_gpr 64 1 s + 0) (read_gpr_zr 64 0 s) s) := by
  unfold arm64
  rw [show decode_raw_inst 0xf9000020 = some (.LDST (.Reg_unsigned_imm
    {size := 3, V := 0, opc := 0, imm12 := 0, Rn := 1, Rt := 0})) from rfl]
  intro s h
  refine ⟨?_, by simpa [state_simp_rules] using h⟩
  rfl

end Klean.Isa.IsaDischarge
