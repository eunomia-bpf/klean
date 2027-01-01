import X86.Semantics

/-! x87 control projection for long mode. The local ISA has no 80-bit stack.
Keep the escape and operand, and use fresh arbitrary bits for pending exceptions
and results visible outside that stack. No numerical, stack depth, MMX alias
or exception delivery property follows from this projection. -/
namespace Solver.Binary.Floating
open X86

inductive Instruction where
  | wait
  | reg (escape modrm : Nat)
  | mem (escape digit : Nat) (ea : Ea) (store : Bool) (bytes : Nat)
  deriving Repr, DecidableEq

/-- Register encodings have their own opcode map. In particular, ModRM.reg
is not a memory format selector when mod = 3. Reject reserved entries. -/
def register? (op m : Nat) : Option Instruction := do
  guard (0xc0 ≤ m && m ≤ 0xff)
  let valid : Bool := match op with
    | 0xd8 => true
    | 0xd9 => m < 0xd0 || [0xd0, 0xe0, 0xe1, 0xe4, 0xe5].contains m ||
              (0xe8 ≤ m && m != 0xef)
    | 0xda => m < 0xe0 || m == 0xe9
    | 0xdb => m < 0xe0 || m == 0xe2 || m == 0xe3 || (0xe8 ≤ m && m < 0xf8)
    | 0xdc => m < 0xd0 || 0xe0 ≤ m
    | 0xdd => m < 0xc8 || (0xd0 ≤ m && m < 0xf0)
    | 0xde => m < 0xd0 || m == 0xd9 || 0xe0 ≤ m
    | 0xdf => m == 0xe0 || (0xe8 ≤ m && m < 0xf8)
    | _ => false
  guard valid
  return .reg op m

/-- Default operand-size memory formats. The environment and full save
area take 28 and 108 bytes respectively. -/
def memory? (op d : Nat) (ea : Ea) : Option Instruction := do
  guard (d < 8)
  let load := fun n => some (Instruction.mem op d ea false n)
  let store := fun n => some (Instruction.mem op d ea true n)
  match op with
  | 0xd8 | 0xda => load 4
  | 0xdc => load 8
  | 0xde => load 2
  | 0xd9 => match d with
    | 0 => load 4 | 2 | 3 => store 4 | 4 => load 28 | 5 => load 2
    | 6 => store 28 | 7 => store 2 | _ => none
  | 0xdb => match d with
    | 0 => load 4 | 1 | 2 | 3 => store 4 | 5 => load 10 | 7 => store 10 | _ => none
  | 0xdd => match d with
    | 0 => load 8 | 1 | 2 | 3 => store 8 | 4 => load 108
    | 6 => store 108 | 7 => store 2 | _ => none
  | 0xdf => match d with
    | 0 => load 2 | 1 | 2 | 3 => store 2 | 4 => load 10 | 5 => load 8
    | 6 => store 10 | _ => store 8
  | _ => none

def checksPending : Instruction → Bool
  | .reg 0xdb 0xe2 | .reg 0xdb 0xe3 | .reg 0xdf 0xe0
  | .mem 0xd9 6 .. | .mem 0xd9 7 .. | .mem 0xdd 6 .. | .mem 0xdd 7 .. => false
  | _ => true

def unavailable (op : Instruction) (cr0 : Val) : Bool :=
  match op with
  | .wait => cr0[1] && cr0[3]
  | _ => cr0[2] || cr0[3]

private def write (m : Mem) (o : Oracle) (a : Val) : Nat → Mem
  | 0 => m
  | n+1 => (write m o a n).write (a + BitVec.ofNat 64 n)
      (({ o with cursor := o.cursor + 8*n }.drawVal 8).1.setWidth 8)

private def output (op : Instruction) (nr : Val) (c : Cpu) : Cpu :=
  match op with
  | .mem _ _ ea true n =>
    { c with mem := write c.mem c.oracle (ea.addr c nr) n,
             oracle := { c.oracle with cursor := c.oracle.cursor + 8*n } }
  | .reg 0xdf 0xe0 =>
    let (v, s) := c.undefVal 16
    s.setReg .w .rax v
  | .reg esc m =>
    if (esc == 0xdb || esc == 0xdf) && 0xe8 ≤ m && m < 0xf8 then
      let (v, s) := c.undefVal 6
      s.setFlags ⟨v[0], v[1], v[2], v[3], v[4], v[5], c.flags.df⟩
    else c
  | _ => c

/-- FWAIT checks MP and TS even though it has no arithmetic operand. A
pending unmasked exception stops local execution before any output. -/
def step (op : Instruction) (len : Nat) (cr0 : Val) (c : Cpu) : Cpu :=
  if unavailable op cr0 then c.halt (.byDesign "#NM")
  else if checksPending op && c.undefBit.1 then c.halt (.byDesign "#MF")
  else
    let nr := c.rip + BitVec.ofNat 64 len
    let s := { c with oracle := if checksPending op then c.undefBit.2.oracle else c.oracle }
    (output op nr s).setRip nr

private theorem stopped (c : Cpu) (e : MsErr) :
    (c.halt e).flags.df = c.flags.df ∧ (c.halt e).stopped = true := by
  cases h : c.ms <;> simp [Cpu.halt, Cpu.stopped, h]

theorem advance (op : Instruction) (len : Nat) (cr0 : Val) (c : Cpu) :
    let t := step op len cr0 c
    t.flags.df = c.flags.df ∧ (t.stopped = true ∨ t.rip = c.rip + BitVec.ofNat 64 len) := by
  have df (s : Cpu) (nr : Val) : (output op nr s).flags.df = s.flags.df := by
    unfold output
    split <;> first | rfl | split <;> rfl
  simp only [step]
  split
  · exact ⟨(stopped ..).1, .inl (stopped ..).2⟩
  split
  · exact ⟨(stopped ..).1, .inl (stopped ..).2⟩
  · refine ⟨?_, .inr rfl⟩
    exact df _ _

def writes (op : Instruction) (nr : Val) (c : Cpu) (addr : Val) : Prop :=
  match op with
  | .mem _ _ ea true n => ∃ j < n, addr = ea.addr c nr + BitVec.ofNat 64 j
  | _ => False

theorem frame (op : Instruction) (len : Nat) (cr0 : Val) (c : Cpu) (addr : Val)
    (outside : ¬writes op (c.rip + BitVec.ofNat 64 len) c addr) :
    (step op len cr0 c).mem.read addr = c.mem.read addr := by
  have same (o : Oracle) (a : Val) (n : Nat)
      (h : ¬∃ j < n, addr = a + BitVec.ofNat 64 j) :
      (write c.mem o a n).read addr = c.mem.read addr := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [write, Mem.read_write_ne _ _ _ _ (fun eq => h ⟨n, by omega, eq⟩)]
      exact ih (fun ⟨j, lt, eq⟩ => h ⟨j, by omega, eq⟩)
  have halt (e : MsErr) : (c.halt e).mem = c.mem := by unfold Cpu.halt; split <;> rfl
  simp only [step]
  split
  · rw [halt]
  split
  · rw [halt]
  simp only [Cpu.setRip_mem]
  unfold output
  split
  · apply same; exact outside
  all_goals first | rfl | split <;> rfl

end Solver.Binary.Floating
