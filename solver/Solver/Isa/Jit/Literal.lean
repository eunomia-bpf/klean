import Solver.Isa.Jit.X86
import Solver.Isa.Jit.Arm
import Solver.Isa.Jit.Expansion

/-! Scalar literal synthesis. x86 uses the B8+rd immediate form and
register-direct unary operations. AArch64 uses wide immediate inserts.
The byte view, execute permission and final register allocation must be
related to the linked program separately. -/
namespace Solver.Isa.Jit.Expansion
open Solver.Core EnvSpec Klean.Isa Klean.Isa.IsaDischarge

namespace X64
open _root_.X86 Solver.Machine.Arch.X86

inductive Action where
  | literal (v : Val)
  | unary (k : UnKind)

structure Code where
  wide : Bool
  dst : GPR
  action : Action

def fetch (m : Mem) (pc : Val) (n : Nat) : Bytes :=
  (List.range n).map fun j => m.read (pc + BitVec.ofNat 64 j)

theorem fetch_append (m : Mem) (pc : Val) (a b : Nat) :
    fetch m pc (a + b) = fetch m pc a ++ fetch m (pc + BitVec.ofNat 64 a) b := by
  simp [fetch, List.range_add, List.map_map, Function.comp_def, BitVec.ofNat_add, BitVec.add_assoc]

namespace Code

def size (k : Code) : Size := if k.wide then .q else .d

def bytes (k : Code) : Bytes :=
  let r := k.dst.index.val
  let rex : Bytes := if k.wide then [if r < 8 then 0x48 else 0x49]
                     else if r < 8 then [] else [0x41]
  let low := BitVec.ofNat 8 (r % 8)
  rex ++ match k.action with
  | .literal v => (0xb8 + low) :: bytesOfWith v k.size.bytes
  | .unary u =>
    let (op, ext) : BitVec 8 × BitVec 8 := match u with
      | .inc => (0xff, 0xc0)
      | .dec => (0xff, 0xc8)
      | .not => (0xf7, 0xd0)
      | .neg => (0xf7, 0xd8)
    [op, ext + low]

def instr (k : Code) : Instr :=
  ⟨match k.action with
    | .literal v => .mov k.size (.reg k.dst) (.imm (Value.trunc k.size v))
    | .unary u => .un u k.size (.reg k.dst), k.bytes.length⟩

/-- Witness-directed decoding checks the full encoding, including REX,
ModR/M, immediate width and the end of the input. -/
def decode (k : Code) (bs : Bytes) : Option Instr :=
  if bs = k.bytes then some k.instr else none

theorem decoded (k : Code) (bs : Bytes) (op : Instr) :
    k.decode bs = some op ↔ bs = k.bytes ∧ op = k.instr := by
  unfold decode
  split <;> simp_all [eq_comm]

def update (k : Code) (s : Cpu) : Cpu :=
  let z := k.size
  let x := s.getReg z k.dst
  let (v, f) := match k.action with
    | .literal v => (Value.trunc z v, s.flags)
    | .unary .not => (Value.trunc z (~~~x), s.flags)
    | .unary .neg => (Flags.subResult z 0 x, Flags.neg z x s.flags)
    | .unary .inc => (Flags.addResult z x 1, Flags.inc z x s.flags)
    | .unary .dec => (Flags.subResult z x 1, Flags.dec z x s.flags)
  ((s.setFlags f).setReg z k.dst v).advance k.bytes.length

theorem checked (k : Code) : x86 [k.instr] k.update := by
  apply x86_one
  intro s live
  cases k with
  | mk w r op =>
    cases op with
    | literal v =>
      refine ⟨?_, live⟩
      simp only [instr, step, live, Bool.false_eq_true, ite_false, wellFormed2, Operand.isMem,
        Bool.false_and, Bool.not_false, Bool.not_true, Cpu.readOperand, Value.trunc_trunc]
      rfl
    | unary u =>
      cases u <;> refine ⟨?_, live⟩ <;>
        simp only [instr, step, live, Bool.false_eq_true, ite_false] <;> rfl

theorem linear (k : Code) (s : Cpu) :
    (k.update s).mem = s.mem ∧ (k.update s).rip = s.rip + BitVec.ofNat 64 k.bytes.length := by
  cases h : k.action with
  | literal => rw [update, h]; exact ⟨rfl, rfl⟩
  | unary u => cases u <;> rw [update, h] <;> exact ⟨rfl, rfl⟩

end Code

def encoding (w : Bool) (r : GPR) (v : Val) (u : UnKind) :=
  (Code.mk w r (.literal v)).bytes ++ (Code.mk w r (.unary u)).bytes

theorem complement (w : Bool) (r : GPR) (v : Val) (s : Cpu) :
    let a := Code.mk w r (.literal v)
    let b := Code.mk w r (.unary .not)
    let t := b.update (a.update s)
    t.regs.get r = Value.trunc a.size (~~~v) ∧ t.mem = s.mem ∧ t.flags = s.flags := by
  cases w <;> simp [Code.update, Code.size, Cpu.advance, Cpu.setFlags, Cpu.setReg, Cpu.getReg,
    Value.writeView]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [Value.trunc_getLsbD, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
  cases decide (j < Size.d.bits) <;> simp

def delta (k : Code) (s : Cpu) : Delta GPR :=
  { pc := s.rip + BitVec.ofNat 64 k.bytes.length
    dst := some (k.dst, (k.update s).regs.get k.dst) }

theorem observed (k : Code) (s : Cpu) (live : s.stopped = false) :
    Jit.X64.observe (step k.instr s) = (delta k s).apply (Jit.X64.observe s) := by
  rw [show step k.instr s = k.update s from (k.checked s live).1]
  simp only [Jit.X64.observe, delta, Delta.apply, patch, (k.linear s).1, (k.linear s).2]
  congr 1
  funext r
  by_cases eq : k.dst = r
  · subst r; simp
  · cases h : k.action with
    | literal => simp [Code.update, h, Cpu.setFlags, Cpu.setReg, eq, Ne.symm eq]
    | unary u => cases u <;> simp [Code.update, h, Cpu.setFlags, Cpu.setReg, eq, Ne.symm eq]

def execute (k : Code) (s : Cpu) : Cpu :=
  match k.decode (fetch s.mem s.rip k.bytes.length) with
  | some op => step op s
  | none => s.halt (.unimplemented "literal instruction encoding mismatch")

theorem fetched (k : Code) (s : Cpu) (bs : Bytes) (ok : (k.decode bs).isSome = true)
    (image : fetch s.mem s.rip bs.length = bs) : execute k s = step k.instr s := by
  have eq : bs = k.bytes := by simpa [Code.decode] using ok
  subst bs
  unfold execute
  rw [(k.decoded _ _).mpr ⟨image, rfl⟩]

def backend (p : Platform) : Backend (platform p) Code GPR where
  family k := if k.wide then match k.action with
    | .literal _ => .alu64Imm
    | .unary _ => .alu64Reg
    else .alu32
  check k bs := (k.decode bs).isSome
  ready _ bs a := fetch a.isa.mem a.isa.rip bs.length = bs
  live a := a.isa.stopped = false
  observe a := Jit.X64.observe a.isa
  execute k a := retire a (execute k a.isa)
  effect k a := delta k a.isa
  correct := by
    intro k bs a ok image live
    change (execute k a.isa).stopped = false ∧ Jit.X64.observe (execute k a.isa) = _
    rw [fetched k a.isa bs ok image]
    have eq : step k.instr a.isa = k.update a.isa := (k.checked _ live).1
    exact ⟨eq.symm ▸ (k.checked _ live).2, observed k _ live⟩

def mixed (p : Platform) := (Jit.X64.backend p).union (backend p) rfl rfl

end X64

namespace A64
open Solver.Machine.Arch.Arm

variable (k : Move_wide_imm_cls)

/-- Reject reserved opcodes and out-of-range halfwords before constructing
an executable piece. The decoder checks the fixed field as well. -/
def Valid : Prop :=
  decode_raw_inst k.toBitVec32 = some (.DPI (.Move_wide_imm k)) ∧
  k.opc ≠ 1#2 ∧ ¬(k.sf = 0#1 ∧ k.hw.getLsbD 1 = true)

instance : Decidable (Valid k) := by unfold Valid; infer_instance

def width := 32 <<< k.sf.toNat

def value (s : ArmState) : BitVec (width k) :=
  let prev := if k.opc = 3 then read_gpr_zr (width k) k.Rd s else 0
  let v := BitVec.partInstall (k.hw ++ 0#4).toNat 16 k.imm16 prev
  if k.opc = 0 then ~~~v else v

def update (s : ArmState) : ArmState :=
  write_pc (read_pc s + 4) (write_gpr_zr (width k) k.Rd (value k s) s)

theorem checked (valid : Valid k) : arm64 k.toBitVec32 (update k) := by
  unfold arm64
  rw [valid.1]
  intro s live
  refine ⟨?_, ?_⟩
  · change DPI.exec_move_wide_imm k s = _
    rw [DPI.exec_move_wide_imm, ite_eq_right valid.2.1, ite_eq_right valid.2.2]
    unfold update
    have pc (v : BitVec (width k)) :
        read_pc (write_gpr_zr (width k) k.Rd v s) = read_pc s := by
      unfold write_gpr_zr
      split <;> simp [state_simp_rules]
    rw [← pc (value k s)]
    rfl
  · unfold update write_gpr_zr
    split <;> simpa [state_simp_rules] using live

theorem result (s : ArmState) :
    read_gpr 64 k.Rd (update k s) =
      if k.Rd = 31#5 then read_gpr 64 k.Rd s else (value k s).setWidth 64 := by
  by_cases zr : k.Rd = 31#5 <;> simp [update, state_simp_rules, zr]

def delta (s : ArmState) : Delta (BitVec 5) :=
  { pc := read_pc s + 4
    dst := if k.Rd = 31#5 then none else some (k.Rd, (value k s).setWidth 64) }

theorem observed (s : ArmState) :
    Jit.A64.observe (update k s) = (delta k s).apply (Jit.A64.observe s) := by
  by_cases zr : k.Rd = 31#5
  · simp [Jit.A64.observe, delta, Delta.apply, patch, update, state_simp_rules, read_mem_of_w, zr]
  simp only [Jit.A64.observe, delta, Delta.apply, patch, ite_eq_right zr]
  congr 1
  · simp [update, state_simp_rules]
  · funext r
    by_cases diff : r = k.Rd
    · subst r; simpa [zr] using result k s
    · simp [update, state_simp_rules, zr, diff]
  · funext x
    simp [update, state_simp_rules, read_mem_of_w, zr]

def backend (p : Platform) : Backend (platform p) Move_wide_imm_cls (BitVec 5) where
  family op := if op.sf = 1 then .alu64Imm else .alu32
  check op bs := decide (bs = bytesOfWith (op.toBitVec32.setWidth 64) 4 ∧ Valid op)
  ready op _ a := fetch_inst (read_pc a.isa) a.isa = some op.toBitVec32
  live a := read_err a.isa = .None
  observe a := Jit.A64.observe a.isa
  execute _ a := { a with isa := stepi a.isa }
  effect op a := delta op a.isa
  correct := by
    intro op bs a ok fetched live
    obtain ⟨eq, running⟩ := arm64_step (checked op (of_decide_eq_true ok).2) a.isa live fetched
    change read_err (stepi a.isa) = .None ∧ Jit.A64.observe (stepi a.isa) = _
    rw [eq]
    exact ⟨running, observed op _⟩

def mixed (p : Platform) := (Jit.A64.backend p).union (backend p) rfl rfl

end A64
end Solver.Isa.Jit.Expansion
