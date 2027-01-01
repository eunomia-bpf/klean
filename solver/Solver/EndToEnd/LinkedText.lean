/-
  Solver.EndToEnd.LinkedText — Properties of code decoded from linked bytes.

  A table lists instructions as (link address, bytes). The checker decodes each
  entry, requires an instruction that cannot store, and requires every direct
  successor to be listed. Branches and tail jumps into other functions are
  ordinary successors. Calls, pushes, memory destinations, indirect transfers
  and unsupported encodings are rejected.

  The machine fetches from its own memory. Other processors, devices and
  handlers may change anything except the selected processor's registers and
  the listed bytes. Starting at a listed address, every reachable state fetches
  a listed instruction whose execution leaves memory unchanged, up to and
  including the first return. Where a return goes is outside this property.
-/
import Solver.Core
import Solver.Machine.Arch.Decode
import Solver.Machine.Arch.X86

namespace Solver.EndToEnd.LinkedText
open Solver.Core Solver.Machine.Arch Solver.Machine.Arch.X86 _root_.X86

abbrev Entry := Nat × List UInt8
abbrev Table := List Entry

def isReg : Operand → Bool
  | .reg .. => true
  | _ => false

/-- Forms whose execution cannot change memory. -/
def quiet : _root_.X86.Op → Bool
  | .mov _ dst _ => isReg dst
  | .bin .cmp .. | .bin .test .. => true
  | .bin _ _ dst _ => isReg dst
  | .un _ _ dst => isReg dst
  | .shift _ _ dst _ => isReg dst
  | .setcc _ dst => isReg dst
  | .pop _ dst => isReg dst
  | .lea .. | .movx .. | .cmov .. | .cext .. => true
  | .nop _ | .endbr64 | .leave | .ret => true
  | .jmp (.rel _) | .jcc .. => true
  | _ => false

private theorem setRipChecked_spec (s : Cpu) (v : BitVec 64) :
    (s.setRipChecked v).mem = s.mem ∧
      ((s.setRipChecked v).rip = v ∨ (s.setRipChecked v).rip = s.rip) := by
  unfold Cpu.setRipChecked Cpu.halt
  split
  · exact ⟨rfl, .inl rfl⟩
  · split <;> exact ⟨rfl, .inr rfl⟩

private theorem undefBit_mem (s : Cpu) : s.undefBit.2.mem = s.mem := rfl

private theorem writeReg_mem (s : Cpu) (sz : Size) (n v : Val) {o : Operand}
    (h : isReg o = true) : (s.writeOperand sz n o v).mem = s.mem := by
  cases o <;> first | rfl | cases h

/-- Direct successors of an instruction at `a`. A return has none. -/
def successors (a : BitVec 64) (i : Instr) : List (BitVec 64) :=
  let next := a + BitVec.ofNat 64 i.len
  match i.op with
  | .ret => []
  | .jmp (.rel d) => [next + d]
  | .jcc _ d => [next, next + d]
  | _ => [next]

def listed (t : Table) (a : BitVec 64) : Bool :=
  t.any fun e => BitVec.ofNat 64 e.1 == a

def checkEntry (t : Table) (e : Entry) : Bool :=
  match Decode.decode e.2 with
  | some i =>
    i.len == e.2.length && quiet i.op &&
      (successors (BitVec.ofNat 64 e.1) i).all (listed t)
  | none => false

/-- Two entries either occupy disjoint address ranges or list the same byte at
every shared address. -/
def agree (e f : Entry) : Bool :=
  decide (e.1 + e.2.length ≤ f.1) || decide (f.1 + f.2.length ≤ e.1) ||
    (List.range e.2.length).all fun j =>
      decide (e.1 + j < f.1) || decide (f.1 + f.2.length ≤ e.1 + j) ||
        e.2[j]? == f.2[e.1 + j - f.1]?

def consistent (t : Table) : Bool :=
  t.all fun e => decide (e.1 + e.2.length ≤ 2 ^ 64) && t.all (agree e)

def check (t : Table) (entry : Nat) : Bool :=
  listed t (BitVec.ofNat 64 entry) && t.all (checkEntry t) && consistent t

/-- The memory holds every listed instruction at its address. -/
def Holds (m : Mem) (t : Table) : Prop :=
  ∀ e ∈ t, ∀ j (h : j < e.2.length),
    m.read (BitVec.ofNat 64 e.1 + BitVec.ofNat 64 j) = e.2[j].toBitVec

private def cells (t : Table) : List (BitVec 64 × BitVec 8) :=
  t.flatMap fun e => e.2.mapIdx fun j b => (BitVec.ofNat 64 (e.1 + j), b.toBitVec)

private theorem read_cells (l : List (BitVec 64 × BitVec 8)) (a : BitVec 64) (b : BitVec 8)
    (same : ∀ c ∈ l, c.1 = a → c.2 = b) (m : Mem) (have_ : (a, b) ∈ l ∨ m.read a = b) :
    (l.foldl (fun m c => m.write c.1 c.2) m).read a = b := by
  induction l generalizing m with
  | nil => simpa using have_
  | cons c rest ih =>
    refine ih (fun d mem => same d (List.mem_cons_of_mem _ mem)) _ ?_
    by_cases at_ : c.1 = a
    · right
      rw [← at_, Mem.read_write_same]
      exact same c List.mem_cons_self at_
    rcases have_ with mem | old
    · rcases List.mem_cons.mp mem with head | tail
      · exact absurd (congrArg Prod.fst head).symm at_
      · exact .inl tail
    · right
      rw [Mem.read_write_ne _ _ _ _ (Ne.symm at_)]
      exact old

/-- The memory premise is satisfiable for every consistent table. -/
theorem holds_of_consistent {t : Table} (ok : consistent t = true) : ∃ m, Holds m t := by
  refine ⟨(cells t).foldl (fun m c => m.write c.1 c.2) {}, fun e mem j hj => ?_⟩
  have all := List.all_eq_true.mp ok
  have bound : ∀ f ∈ t, f.1 + f.2.length ≤ 2 ^ 64 := fun f m =>
    of_decide_eq_true (Bool.and_eq_true_iff.mp (all f m)).1
  rw [← BitVec.ofNat_add]
  refine read_cells _ _ _ ?_ _ (.inl ?_)
  · intro c hc addr
    obtain ⟨f, fm, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp hc
    have be := bound e mem
    have bf := bound f fm
    have eq : f.1 + k = e.1 + j := by
      have := congrArg BitVec.toNat addr
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show f.1 + k < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show e.1 + j < 2 ^ 64 by omega)] using this
    have pair := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (all e mem)).2 f fm
    simp only [agree, Bool.or_eq_true, decide_eq_true_eq] at pair
    rcases pair with (apart | apart) | shared
    · omega
    · omega
    have at_ := List.all_eq_true.mp shared j (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at at_
    rcases at_ with (out | out) | same
    · omega
    · omega
    have back : e.1 + j - f.1 = k := by omega
    rw [back, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk] at same
    exact congrArg UInt8.toBitVec (Option.some.inj (eq_of_beq same)).symm
  · exact List.mem_flatMap.mpr ⟨e, mem, List.mem_mapIdx.mpr ⟨j, hj, rfl⟩⟩

def window (s : Cpu) : List UInt8 :=
  (List.range 15).map fun j => UInt8.ofBitVec (s.mem.read (s.rip + BitVec.ofNat 64 j))

def fetch (s : Cpu) : Option Instr := Decode.decode (window s)

theorem fetch_listed {t : Table} {s : Cpu} {e : Entry} {i : Instr} (held : Holds s.mem t)
    (mem : e ∈ t) (at_ : BitVec.ofNat 64 e.1 = s.rip) (dec : Decode.decode e.2 = some i)
    (short : e.2.length ≤ 15) : fetch s = some i := by
  have split : window s = e.2 ++ (window s).drop e.2.length := by
    conv => lhs; rw [← List.take_append_drop e.2.length (window s)]
    congr 1
    apply List.ext_getElem
    · simp [window]; omega
    intro j h₁ h₂
    have byte := held e mem j h₂
    rw [at_] at byte
    simp [window, byte]
  unfold fetch
  rw [split]
  exact Decode.decode_append dec _

private theorem decode_short {bs : List UInt8} {i : Instr} (h : Decode.decode bs = some i) :
    i.len ≤ 15 := by
  unfold Decode.decode at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- A quiet instruction leaves memory unchanged and, unless it returns, stays
put or moves to a direct successor. -/
theorem quiet_step (i : Instr) (s : Cpu) (h : quiet i.op = true) :
    (X86.step i s).mem = s.mem ∧
    (i.op ≠ .ret → (X86.step i s).rip = s.rip ∨ (X86.step i s).rip ∈ successors s.rip i) := by
  by_cases stopped : s.stopped = true
  · simp [X86.step, stopped]
  replace stopped : s.stopped = false := Bool.eq_false_iff.mpr stopped
  by_cases bad : i.op.lockIllegal = true
  · have halted : X86.step i s =
        s.halt (.byDesign "lock prefix on a form the SDM does not permit it on (#UD)") := by
      unfold X86.step
      rw [ite_eq_right (by simp [stopped]), ite_eq_left bad]
    rw [halted]
    unfold Cpu.halt
    split <;> exact ⟨rfl, fun _ => .inl rfl⟩
  obtain ⟨op, len⟩ := i
  have fall : ∀ t : Cpu, t.mem = s.mem →
      successors s.rip ⟨op, len⟩ = [s.rip + BitVec.ofNat 64 len] →
      (t.setRip (s.rip + BitVec.ofNat 64 len)).mem = s.mem ∧
      (op ≠ .ret → (t.setRip (s.rip + BitVec.ofNat 64 len)).rip = s.rip ∨
        (t.setRip (s.rip + BitVec.ofNat 64 len)).rip ∈ successors s.rip ⟨op, len⟩) := by
    intro t same succ
    refine ⟨same, fun _ => .inr ?_⟩
    rw [succ]
    exact List.mem_singleton.mpr rfl
  cases op <;> first
    | (simp only [quiet, Bool.false_eq_true] at h; done)
    | simp only [X86.step, stopped, bad, Bool.false_eq_true, ite_false]
  case mov sz dst src =>
    simp only [quiet] at h
    split
    · unfold Cpu.halt
      split <;> exact ⟨rfl, fun _ => .inl rfl⟩
    · exact fall _ (writeReg_mem _ _ _ _ h) rfl
  case bin k sz dst src =>
    have reg : k ≠ .cmp → k ≠ .test → isReg dst = true := fun a b => by
      cases k <;> first | exact h | exact absurd rfl a | exact absurd rfl b
    split
    · unfold Cpu.halt
      split <;> exact ⟨rfl, fun _ => .inl rfl⟩
    · cases k <;> refine fall _ ?_ rfl <;>
        first | rfl | exact writeReg_mem _ _ _ _ (reg (by decide) (by decide))
  case un k sz dst =>
    simp only [quiet] at h
    cases k <;> exact fall _ (writeReg_mem _ _ _ _ h) rfl
  case shift k sz dst amt =>
    simp only [quiet] at h
    split <;> split <;> exact fall _ (writeReg_mem _ _ _ _ h) rfl
  case setcc c dst =>
    simp only [quiet] at h
    exact fall _ (writeReg_mem _ _ _ _ h) rfl
  case pop sz dst =>
    simp only [quiet] at h
    exact fall _ (writeReg_mem _ _ _ _ h) rfl
  case lea sz dst ea => exact fall _ rfl rfl
  case movx k dsz ssz dst src => exact fall _ rfl rfl
  case cmov c sz dst src => exact fall _ rfl rfl
  case cext k => cases k <;> exact fall _ rfl rfl
  case nop dst => exact fall _ rfl rfl
  case endbr64 => exact fall _ rfl rfl
  case leave => exact fall _ rfl rfl
  case jmp target =>
    cases target with
    | indirect o => simp only [quiet, Bool.false_eq_true] at h
    | rel d =>
      obtain ⟨same, moved⟩ := setRipChecked_spec s (s.rip + BitVec.ofNat 64 len + d)
      refine ⟨same, fun _ => ?_⟩
      rcases moved with next | stay
      · exact .inr (next ▸ List.mem_singleton.mpr rfl)
      · exact .inl stay
  case jcc c d =>
    split
    · obtain ⟨same, moved⟩ := setRipChecked_spec s (s.rip + BitVec.ofNat 64 len + d)
      refine ⟨same, fun _ => ?_⟩
      rcases moved with next | stay
      · rw [next]
        exact .inr (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      · exact .inl stay
    · exact ⟨rfl, fun _ => .inr List.mem_cons_self⟩
  case ret =>
    refine ⟨?_, fun h => absurd rfl h⟩
    split
    · rfl
    · unfold Cpu.halt
      split <;> rfl
  all_goals exact Bool.noConfusion h

def arch (cpu : CpuId) {p : Platform} (s : MachineState (platform p)) : State :=
  (s.cpus cpu).arch

/-- The selected processor fetches and executes until it reaches a return.
Any other transition preserves its registers and the listed bytes. -/
inductive Step (p : Platform) (cpu : CpuId) (t : Table) :
    MachineState (platform p) → Label → MachineState (platform p) → Prop where
  | own {s s' : MachineState (platform p)} {i : Instr}
      (fetched : fetch (arch cpu s).isa = some i) (running : i.op ≠ .ret)
      (done : arch cpu s' = retire (arch cpu s) (X86.step i (arch cpu s).isa)) :
      Step p cpu t s .tau s'
  | env {s s' : MachineState (platform p)} {l : Label} {m : Mem}
      (kept : Holds m t)
      (done : (arch cpu s').isa = { (arch cpu s).isa with mem := m }) :
      Step p cpu t s l s'

def machine (p : Platform) (cpu : CpuId) (t : Table) : MachineSemantics (platform p) :=
  ⟨Step p cpu t⟩

structure Safe (t : Table) (s : Cpu) : Prop where
  held : Holds s.mem t
  inside : listed t s.rip = true

private theorem at_listed {t : Table} {entry : Nat} (ok : check t entry = true) {s : Cpu}
    (safe : Safe t s) : ∃ i, fetch s = some i ∧ quiet i.op = true ∧
      (successors s.rip i).all (listed t) = true := by
  obtain ⟨e, mem, at_⟩ := List.any_eq_true.mp safe.inside
  have at_ : BitVec.ofNat 64 e.1 = s.rip := beq_iff_eq.mp at_
  have good := List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 e mem
  unfold checkEntry at good
  split at good
  · next i dec =>
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    obtain ⟨⟨len, q⟩, succ⟩ := good
    refine ⟨i, fetch_listed safe.held mem at_ dec (len ▸ decode_short dec), q, ?_⟩
    rwa [at_] at succ
  · cases good

/-- Write exclusion for the code entered at `entry`: on any platform and
processor, every reachable state fetches an instruction and executing it leaves
memory unchanged. -/
def Closed (t : Table) (entry : Nat) : Prop :=
  ∀ (p : Platform) (cpu : CpuId) (init : MachineState (platform p)),
    Holds (arch cpu init).isa.mem t →
    (arch cpu init).isa.rip = BitVec.ofNat 64 entry →
    ∀ s, Reachable (machine p cpu t) init s →
      ∃ i, fetch (arch cpu s).isa = some i ∧
        (X86.step i (arch cpu s).isa).mem = (arch cpu s).isa.mem

theorem satisfiable {t : Table} {entry : Nat} (ok : check t entry = true) :
    ∃ m, Holds m t :=
  holds_of_consistent (Bool.and_eq_true_iff.mp ok).2

theorem sound {t : Table} {entry : Nat} (ok : check t entry = true) : Closed t entry := by
  intro p cpu init loaded start
  have inv : ∀ s, Reachable (machine p cpu t) init s → Safe t (arch cpu s).isa := by
    refine Reachable.invariant_induction ⟨loaded, ?_⟩ ?_
    · rw [start]
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    intro s l s' safe step
    cases step with
    | @own _ i fetched running done =>
      obtain ⟨j, found, q, succ⟩ := at_listed ok safe
      cases found.symm.trans fetched
      obtain ⟨same, moved⟩ := quiet_step i (arch cpu s).isa q
      have isa : (arch cpu s').isa = X86.step i (arch cpu s).isa := by rw [done]; rfl
      rw [isa]
      refine ⟨same ▸ safe.held, ?_⟩
      rcases moved running with stay | next
      · rw [stay]; exact safe.inside
      · exact List.all_eq_true.mp succ _ next
    | env kept done =>
      rw [done]
      exact ⟨kept, safe.inside⟩
  intro s reach
  obtain ⟨i, found, q, _⟩ := at_listed ok (inv s reach)
  exact ⟨i, found, (quiet_step i (arch cpu s).isa q).1⟩

end Solver.EndToEnd.LinkedText
