import Solver.Isa.JitRefinement
import Solver.Machine.Image

/-! Bind instruction witnesses to file-backed executable bytes in a linked
ELF image. A PC denotes the link-time virtual address. The sealed memory
projection must use the same addresses. Address translation, runtime text
patches and the mapping from source locations to PCs require evidence. -/
namespace Solver.Isa.Jit.Elf
open Solver.Core Solver.Machine.Image

variable {P : Platform} {Op R : Type} [DecidableEq R]

/- Recover candidates from complete instruction spans supplied by a
disassembler. The backend checks every field by re-encoding or decoding.
A candidate alone carries no evidence of an instruction boundary. -/
private def immediate : Bytes → Option (BitVec 32)
  | [a,b,c,d] => some (d ++ c ++ b ++ a)
  | _ => none

private def condition (idx : Nat) : Option X86.Cc :=
  [.o, .no, .b, .ae, .e, .ne, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g][idx]?

private def alu (field : Nat) : Option X64.Alu :=
  [X64.Alu.add, .adc, .or, .and, .sub, .xor].find? (fun k => k.field == field)

private def x86Candidate (bs : Bytes) : Option X64.Code := do
  match bs with
  | [0xc3] => return .exit
  | 0xe8 :: tail => return .call (← immediate tail)
  | 0xe9 :: tail => return .jump (← immediate tail)
  | 0x0f :: cc :: tail =>
    guard (cc.toNat ≥ 0x80)
    return .branch (← condition (cc.toNat - 0x80)) (← immediate tail)
  | _ =>
    let (rex, rest) := match bs with
      | x :: xs => if x.toNat / 16 == 4 then (x.toNat, xs) else (0, bs)
      | [] => (0, [])
    let op :: modrm :: tail := rest | none
    let w := rex.testBit 3
    let field := modrm.toNat / 8 % 8
    let r := X86.GPR.ofIndex (Fin.ofNat 16 (field + 8 * (rex / 4 % 2)))
    let base := X86.GPR.ofIndex (Fin.ofNat 16 (modrm.toNat % 8 + 8 * (rex % 2)))
    match op with
    | 0x8b | 0x89 =>
      let disp := if modrm.toNat % 8 == 4 then tail.drop 1 else tail
      return .mov (op == 0x8b) w r base (← immediate disp)
    | 0x81 => return .alu w (← alu field) base (.imm (← immediate tail))
    | 0x83 => return .alu w (← alu field) base (.short (← tail.head?))
    | _ => return .alu w (← alu (op.toNat / 8)) base (.reg r)

private def armCandidate (bs : Bytes) : Option A64.Code := do
  match ← A64.decode bs with
  | .DPR (.Add_sub_shifted_reg i) => return .reg i.sf i.op i.Rd i.Rn i.Rm
  | .DPI (.Add_sub_imm i) => return .imm i.sf i.op i.Rd i.Rn i.imm12
  | .LDST (.Reg_unsigned_imm i) => return .mov (i.opc == 1) (i.size == 3) i.Rt i.Rn i.imm12
  | .BR (.Compare_branch i) => return .branch i
  | .BR (.Uncond_branch_imm i) => return .direct (i.op == 1) i.imm26
  | .BR (.Uncond_branch_reg i) => return .exit i.Rn
  | _ => none

/-- Fetch coherence and operand guards are independent of the proposed bytes. -/
structure Target (P : Platform) (Op R : Type) [DecidableEq R] where
  machine : Nat
  candidate : Bytes → Option Op
  backend : Backend P Op R
  valid : Op → P.ArchState → Prop
  coherent : P.ArchState → PhysicalMemory → Nat → Prop
  ready : ∀ op a m n, coherent a m n → valid op a →
    backend.ready op ((fetch m (backend.observe a).pc.toNat n).map UInt8.toBitVec) a

private theorem fetch_length (m : PhysicalMemory) (a n : Nat) :
    (fetch m a n).length = n := by
  induction n generalizing a <;> simp_all [fetch]

open Solver.Machine.Arch.X86 in
def x64 (p : Platform) : Target (platform p) X64.Code X86.GPR where
  machine := 62
  candidate := x86Candidate
  backend := X64.backend p
  valid op a := X64.valid op a.isa
  coherent a m n := X64.fetch a.isa n = (fetch m a.isa.rip.toNat n).map UInt8.toBitVec
  ready := by
    intro op a m n same valid
    change X64.fetch a.isa ((fetch m a.isa.rip.toNat n).map UInt8.toBitVec).length = _ ∧ _
    refine ⟨?_, valid⟩
    rw [List.length_map, fetch_length]
    exact same

open Solver.Machine.Arch.Arm in
def a64 (p : Platform) : Target (platform p) A64.Code A64.Reg where
  machine := 183
  candidate := armCandidate
  backend := A64.backend p
  valid op a := A64.valid op a.isa
  coherent a m n := fetch_inst (read_pc a.isa) a.isa =
    A64.word ((fetch m (read_pc a.isa).toNat n).map UInt8.toBitVec)
  ready _ _ _ _ same valid := ⟨same, valid⟩

/-- Standalone assembly has no inline compiler clobber. Failed decoding
stays explicit. Use List.mapM to require full coverage of a supplied range. -/
def decode (tgt : Target P Op R) (bs : Bytes) : Option (Row Op) := do
  let op ← tgt.candidate bs
  guard (tgt.backend.check op bs)
  return ⟨op, bs, none⟩

abbrev Index (Op : Type) := Std.HashMap Word (Row Op)

def lookup (idx : Index Op) : FamilyTable Op := fun pc => idx[pc]?

/-- A single executable segment must contain the entire instruction.
Zero-filled tails and windows crossing a segment boundary are excluded. -/
def backed (img : Image) (pc : Word) (n : Nat) : Bool :=
  match find img pc.toNat with
  | none => false
  | some g => g.exec && n != 0 && decide (pc.toNat + n ≤ g.base + g.data.size)

def bound (img : Image) (keep : Nat → Bool) (pc : Word) (row : Row Op) : Bool :=
  backed img pc row.bytes.length &&
  (window img keep pc.toNat row.bytes.length).map (List.map UInt8.toBitVec) == some row.bytes

variable (tgt : Target P Op R) (keep : Nat → Bool)

/-- Parse once, then check the instruction bytes and reject duplicate PCs
through the same index used for generated code. Only fixed-address ELF64
executables are accepted. No symbol or source name is trusted by the check. -/
def bind (file : ByteArray) (rows : List (Word × Row Op)) : Option (Image × Index Op) := do
  guard (le file 16 2 == some 2 && le file 18 2 == some tgt.machine)
  let img ← parse file false
  guard (!rows.isEmpty && rows.all fun e => bound img keep e.1 e.2)
  let idx ← tgt.backend.index rows ∅
  return (img, idx)

private theorem index_entries (rows : List (Word × Row Op)) (acc idx : Index Op)
    (ok : tgt.backend.index rows acc = some idx)
    (pc : Word) (row : Row Op) :
    idx[pc]? = some row ↔ acc[pc]? = some row ∨ (pc, row) ∈ rows := by
  induction rows generalizing acc with
  | nil => cases ok; simp
  | cons e rest ih =>
    obtain ⟨addr, r⟩ := e
    rw [Backend.index] at ok
    split at ok
    · contradiction
    next rejected =>
      rw [ih _ ok, Std.HashMap.getElem?_insert, List.mem_cons]
      by_cases eq : addr = pc
      · subst addr
        simp at rejected
        simp [Std.HashMap.getElem?_eq_none rejected.1, eq_comm]
      · simp [eq, Ne.symm eq]

variable {tgt keep} {file : ByteArray} {rows : List (Word × Row Op)}
    {img : Image} {idx : Index Op}

structure Valid (tgt : Target P Op R) (keep : Nat → Bool) (file : ByteArray)
    (img : Image) (idx : Index Op) : Prop where
  executable : le file 16 2 = some 2
  arch : le file 18 2 = some tgt.machine
  parsed : parse file false = some img
  checked : tgt.backend.Checked (lookup idx)
  linked : ∀ pc row, lookup idx pc = some row → bound img keep pc row = true

theorem bind_sound (ok : bind tgt keep file rows = some (img, idx)) :
    Valid tgt keep file img idx ∧
    ∀ pc row, lookup idx pc = some row ↔ (pc, row) ∈ rows := by
  simp only [bind, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure,
    Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨_, hdr, _, parsed, _, guards, _, indexed, eq⟩ := ok
  cases eq
  split at hdr
  case isFalse => contradiction
  rename_i header
  split at guards
  case isFalse => contradiction
  rename_i verified
  have exactRows : ∀ pc row, lookup idx pc = some row ↔ (pc, row) ∈ rows := by
    intro pc row
    simpa [lookup] using index_entries tgt _ _ _ indexed pc row
  refine ⟨⟨header.1, header.2, parsed, tgt.backend.checked_rows _ _ indexed, ?_⟩, exactRows⟩
  intro pc row hit
  exact List.all_eq_true.mp verified.2 (pc, row) ((exactRows pc row).mp hit)

/-- Require every supplied instruction span to decode and match the ELF.
The caller supplies boundaries, never register choices or opcodes. -/
def assembly (tgt : Target P Op R) (keep : Nat → Bool) (file : ByteArray)
    (spans : List (Word × Bytes)) : Option (Image × Index Op) := do
  let rows ← spans.mapM fun e => (decode tgt e.2).map (e.1, ·)
  bind tgt keep file rows

theorem assembly_sound {spans : List (Word × Bytes)}
    (ok : assembly tgt keep file spans = some (img, idx)) :
    Valid tgt keep file img idx ∧
    ∀ pc bs, (pc, bs) ∈ spans → ∃ op, lookup idx pc = some ⟨op, bs, none⟩ := by
  obtain ⟨rs, decoded, checked⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v, entries⟩ := bind_sound checked
  refine ⟨v, ?_⟩
  intro pc bs mem
  suffices ∃ op, (pc, (⟨op, bs, none⟩ : Row Op)) ∈ rs by
    obtain ⟨op, found⟩ := this
    exact ⟨op, (entries _ _).mpr found⟩
  clear entries checked v ok
  induction spans generalizing rs with
  | nil => contradiction
  | cons e es ih =>
    rw [List.mapM_cons] at decoded
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at decoded
    obtain ⟨_, ⟨r, hr, rfl⟩, rest, tail, eq⟩ := decoded
    cases eq
    rcases List.mem_cons.mp mem with eq | later
    · subst e
      simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨op, _, _, _, eq⟩ := hr
      cases eq
      exact ⟨op, List.mem_cons_self⟩
    · obtain ⟨op, h⟩ := ih rest tail later
      exact ⟨op, List.mem_cons_of_mem _ h⟩

/-- At every reachable state, the fetched bytes of any indexed row come
from this image. Interference must preserve the chosen code footprint. -/
theorem Valid.fetch_eq (v : Valid tgt keep file img idx)
    {M : MachineSemantics P} {init s : MachineState P}
    (loaded : Loaded img init.memory) (protect : Protects M init img keep)
    (reach : Reachable M init s) {pc : Word} {row : Row Op}
    (hit : lookup idx pc = some row) :
    backed img pc row.bytes.length = true ∧
    (fetch s.memory pc.toNat row.bytes.length).map UInt8.toBitVec = row.bytes := by
  have h := v.linked _ _ hit
  simp only [bound, Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff] at h
  obtain ⟨ok, bytes, win, eq⟩ := h
  exact ⟨ok, by rw [(protect.reachable (loaded.sealed keep) s reach).fetch_eq win, eq]⟩

/-- The table dispatcher requires live state and defined operands. It has
no premise equating an instruction witness to the current fetch. -/
def dispatch (tgt : Target P Op R) (idx : Index Op) : CpuRule P := fun i c l d =>
  ∃ row, lookup idx (tgt.backend.observe c.arch).pc = some row ∧
    tgt.backend.live c.arch ∧ tgt.valid row.op c.arch ∧ l = row.label i ∧
    d = { c with arch := tgt.backend.execute row.op c.arch }

/-- The instruction port must agree with the physical projection at issue.
This remains a platform obligation even for a read-only segment. -/
def Coherent (tgt : Target P Op R) (idx : Index Op) (M : MachineSemantics P)
    (init : MachineState P) : Prop :=
  ∀ s, Reachable M init s → ∀ i row,
    lookup idx (tgt.backend.observe (s.cpus i).arch).pc = some row →
    tgt.coherent (s.cpus i).arch s.memory row.bytes.length

theorem Valid.issue (v : Valid tgt keep file img idx)
    {M : MachineSemantics P} {init s : MachineState P}
    (loaded : Loaded img init.memory) (protect : Protects M init img keep)
    (port : Coherent tgt idx M init) (reach : Reachable M init s)
    {i : CpuId} {l : Label} {d : CpuState P}
    (step : dispatch tgt idx i (s.cpus i) l d) :
    tgt.backend.actual (lookup idx) i (s.cpus i) l d := by
  obtain ⟨row, hit, live, valid, label, post⟩ := step
  have ready := tgt.ready _ _ _ _ (port s reach i row hit) valid
  rw [(v.fetch_eq loaded protect reach hit).2] at ready
  exact ⟨row, ⟨hit, live, ready⟩, label, post⟩

/-- Retain each environment step, CPU retirement and compiler marker.
The simulation starts at the specified loaded state and tracks reachability
so that protection and coherence are needed only on real prefixes. -/
def Valid.simulation (v : Valid tgt keep file img idx)
    (env : MachineSemantics P) (init : MachineState P)
    (loaded : Loaded img init.memory)
    (protect : Protects (CpuRule.interleave (dispatch tgt idx) env) init img keep)
    (port : Coherent tgt idx (CpuRule.interleave (dispatch tgt idx) env) init) :
    ForwardSim (CpuRule.interleave (dispatch tgt idx) env)
      (CpuRule.interleave (tgt.backend.spec (lookup idx)) env) some where
  rel s t := Reachable (CpuRule.interleave (dispatch tgt idx) env) init s ∧ s = t
  sim := by
    rintro s l t _ ⟨reach, rfl⟩ step
    refine ⟨t, Steps.single (l := l) ?_, reach.step step, rfl⟩
    rcases step with ⟨i, d, cpu, post⟩ | other
    · exact Or.inl ⟨i, d, tgt.backend.sound _ v.checked _ _ _ _
        (v.issue loaded protect port reach cpu), post⟩
    · exact Or.inr other

/-- Guest execution for CPU-only traces. Physical memory is unchanged
by this projection. Instruction-port coherence must still account for
stores through aliases of code and any separate instruction cache. -/
theorem Valid.guest (v : Valid tgt keep file img idx)
    {Q : Platform} {V : Type} (regs : RegMap V R) (mem : MemRel)
    (vm : CpuRule Q) (rel : Snapshot V → CpuState Q → Prop)
    (transfer : ∀ f, tgt.backend.Implements (lookup idx) regs mem vm rel f)
    {s t : MachineState P} {u : MachineState Q} {tr : Trace}
    (loaded : Loaded img s.memory)
    (port : Coherent tgt idx (CpuRule.machine (dispatch tgt idx)) s)
    (start : ∀ i, rel (tgt.backend.project regs mem (s.cpus i).arch) (u.cpus i))
    (path : Steps (CpuRule.machine (dispatch tgt idx)) s tr t) :
    ∃ w, Steps (CpuRule.machine vm) u (mapTrace some tr) w ∧
      ∀ i, rel (tgt.backend.project regs mem (t.cpus i).arch) (w.cpus i) := by
  have protect : Protects (CpuRule.machine (dispatch tgt idx)) s img keep := by
    rintro _ _ _ _ ⟨_, _, _, rfl⟩ _ _ _
    rfl
  have actual : Steps (CpuRule.machine (tgt.backend.actual (lookup idx))) s tr t := by
    suffices ∀ a b labels, Steps (CpuRule.machine (dispatch tgt idx)) a labels b →
        Reachable (CpuRule.machine (dispatch tgt idx)) s a →
        Steps (CpuRule.machine (tgt.backend.actual (lookup idx))) a labels b from
      this _ _ _ path (.refl _)
    intro a b labels steps
    induction steps with
    | refl => exact fun _ => .refl _
    | step h _ ih =>
      intro reach
      have next := reach.step h
      obtain ⟨i, d, cpu, post⟩ := h
      exact .step ⟨i, d, v.issue loaded protect port reach cpu, post⟩ (ih next)
  exact (tgt.backend.vmSim _ regs mem v.checked vm rel transfer).sound_steps actual (s₂ := u) start

end Solver.Isa.Jit.Elf
