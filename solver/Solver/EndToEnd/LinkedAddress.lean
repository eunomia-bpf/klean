import Solver.EndToEnd.LinkedPointer

/-! An immediate MOV that puts a function address in a 64-bit register, and
the instruction at the resulting address, on one loaded ELF64 image. Nothing
here says that the site is reached or that the register is later used as a
destination. -/
namespace Solver.EndToEnd.LinkedAddress
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image
open Solver.EndToEnd.LinkedBlock Solver.Isa.Jit X86

/-- The register, instruction bytes and function symbol are proposals. -/
structure Row where
  site : Nat
  code : Bytes
  reg : GPR
  pc : Nat
  first : Bytes
  table : Nat
  symbol : Nat
  extent : Nat

def loads (r : Row) : Bool :=
  match decode r.code with
  | some (.mov .q d (.imm v)) => decide (d = r.reg ∧ v = BitVec.ofNat 64 r.pc)
  | _ => false

theorem loads_exact {r : Row} (ok : loads r = true) :
    decode r.code = some (.mov .q r.reg (.imm (BitVec.ofNat 64 r.pc))) := by
  unfold loads at ok
  split at ok <;> try contradiction
  next h =>
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true ok
    exact h

def inspect (f : File) (source text : Mapping) (r : Row) : Bool :=
  decide (source.base ≤ r.site ∧ r.site + r.code.length ≤ source.base + source.len ∧
    text.base ≤ r.pc ∧ r.pc + r.first.length ≤ text.base + text.len ∧
    r.first.length ≤ r.extent ∧ 0 < r.extent) &&
  f.function r.table r.symbol r.pc r.extent &&
  (f.slice (source.off + (r.site - source.base)) r.code.length).map UInt8.toBitVec == r.code &&
  (f.slice (text.off + (r.pc - text.base)) r.first.length).map UInt8.toBitVec == r.first &&
  loads r &&
  (Solver.Binary.decode (r.first.map UInt8.ofBitVec)).isSome

variable {p : Platform}

def start (m : Mem) (r : Row) (s : State p) (i : CpuId) : State p :=
  install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 r.site, ms := none } [r.code]

/-- The MOV has exactly one successor. That state holds the function address,
has the same memory, and fetches a decodable instruction through the register. -/
def Transfers (s : State p) (i : CpuId) (r : Row) : Prop :=
  ∃ t, (∀ l u, (machine p i true).step s l u ↔ l = .tau ∧ u = t) ∧
    (cpu t i).regs.get r.reg = BitVec.ofNat 64 r.pc ∧
    (cpu t i).rip = (cpu s i).rip + BitVec.ofNat 64 r.code.length ∧
    (cpu t i).stopped = false ∧
    (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory ∧
    Solver.Isa.Jit.Expansion.X64.fetch (cpu t i).mem ((cpu t i).regs.get r.reg) r.first.length =
      r.first ∧
    (Solver.Binary.decode (r.first.map UInt8.ofBitVec)).isSome = true

private theorem transfers {m : Mem} {r : Row} (s : State p) (i : CpuId)
    (dec : decode r.code = some (.mov .q r.reg (.imm (BitVec.ofNat 64 r.pc))))
    (site : (fetch (mirror m) r.site r.code.length).map UInt8.toBitVec = r.code)
    (target : (fetch (mirror m) r.pc r.first.length).map UInt8.toBitVec = r.first)
    (next : (Solver.Binary.decode (r.first.map UInt8.ofBitVec)).isSome = true) :
    Transfers (start m r s i) i r := by
  have live : (cpu (start m r s i) i).ms = none := by simp [start]
  have mem : (cpu (start m r s i) i).mem = m := by simp [start]
  have rip : (cpu (start m r s i) i).rip = BitVec.ofNat 64 r.site := by simp [start]
  have xs : code (start m r s i) i = [r.code] := code_install ..
  have ram : (start m r s i).memory = mirror m := rfl
  generalize start m r s i = a at live mem rip xs ram ⊢
  have hit : Solver.Isa.Jit.Expansion.X64.fetch (cpu a i).mem (cpu a i).rip r.code.length =
      r.code := by rw [mem, rip, mirror_fetch]; exact site
  let c := (Action.mov .q r.reg (.imm (BitVec.ofNat 64 r.pc))).run r.code.length (cpu a i)
  have exec : c = ((cpu a i).setReg .q r.reg (BitVec.ofNat 64 r.pc)).setRip
      ((cpu a i).rip + BitVec.ofNat 64 r.code.length) := by
    have legal : (Op.mov .q (.reg r.reg) (.imm (BitVec.ofNat 64 r.pc))).lockIllegal = false :=
      (decodeWith_exact dec).2
    simp only [c, Action.run, Action.op, X86.step, Cpu.stopped, live, Option.isSome_none, legal,
      Bool.false_eq_true, ite_false]
    have whole : Value.trunc .q (BitVec.ofNat 64 r.pc) = BitVec.ofNat 64 r.pc := by
      change _ &&& BitVec.allOnes 64 = _
      exact BitVec.and_allOnes
    simp [wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.readOperand, whole]
  have reg : c.regs.get r.reg = BitVec.ofNat 64 r.pc := by
    rw [exec]
    exact Regs.get_set_same ..
  have same : c.mem = m := by rw [exec]; exact mem
  let b := install a i c []
  refine ⟨b, fun l u => ?_, ?_, ?_, ?_, ?_, ?_, ?_, next⟩
  · simp [machine, xs, hit, dec, b, c]
  · rw [cpu_install]; exact reg
  · rw [cpu_install, exec]; rfl
  · rw [cpu_install, exec]
    change (cpu a i).ms.isSome = false
    rw [live]; rfl
  · rw [cpu_install, same, mem]
  · change mirror c.mem = a.memory
    rw [same, ram]
  · rw [cpu_install, same, reg, mirror_fetch]; exact target

/-- A range inside one executable load segment. -/
def Executable (img : Image) (a n : Nat) : Prop :=
  ∃ g ∈ img.segments, g.exec = true ∧ g.base ≤ a ∧ a + n ≤ g.base + g.size

def Receipt (f : File) (img : Image) (r : Row) : Prop :=
  parse f.bytes false = some img ∧ f.function r.table r.symbol r.pc r.extent = true ∧
  0 < r.extent ∧ Executable img r.site r.code.length ∧ Executable img r.pc r.first.length ∧
  decode r.code = some (.mov .q r.reg (.imm (BitVec.ofNat 64 r.pc))) ∧
  ∀ prior, let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧
    ∀ (p : Platform) (s : State p) (i : CpuId), Transfers (start m r s i) i r

theorem batch {f : File} {img : Image} {source text : Mapping} {rows : List Row}
    (parsed : parse f.bytes false = some img)
    (sv : source.ok f) (sm : source.segment f ∈ img.segments)
    (tv : text.ok f) (tm : text.segment f ∈ img.segments)
    (ok : rows.all (inspect f source text) = true) :
    ∀ r ∈ rows, Receipt f img r := by
  intro r hr
  have h := List.all_eq_true.mp ok r hr
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨sl, sh, tl, th, within, sized⟩, sym⟩, here⟩, there⟩, mov⟩, next⟩ := h
  have dec := loads_exact mov
  have exec (g : Mapping) (valid : g.ok f) (mem : g.segment f ∈ img.segments) (a n : Nat)
      (lo : g.base ≤ a) (hi : a + n ≤ g.base + g.len) : Executable img a n :=
    ⟨_, mem, rfl, lo, Nat.le_trans hi (Nat.add_le_add_left valid.2 _)⟩
  refine ⟨parsed, sym, sized, exec source sv sm _ _ sl sh, exec text tv tm _ _ tl th, dec,
    fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, fun _ s i => transfers s i dec ?_ ?_ next⟩
  · rw [fetch_slice sv sm loaded sl sh, here]
  · rw [fetch_slice tv tm loaded tl th, there]

end Solver.EndToEnd.LinkedAddress
