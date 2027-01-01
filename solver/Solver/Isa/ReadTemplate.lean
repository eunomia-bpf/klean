import X86.Semantics

/-! x86-64 inline assembly templates whose single instruction cannot store to
memory. A template is recognized from its mnemonic and operand shapes, so the
result does not depend on the symbols or registers substituted into it.

A segment-relative first operand is a memory operand. No `mov` has two of
those, and the bit-counting group only writes a register, so every encoding of
a recognized template has a register destination. BT writes only flags,
whatever its operands are, and UD2 faults. -/
namespace Solver.Isa.ReadTemplate

inductive Kind where
  | load
  | scan
  | relax
  | test
  | trap
  deriving Repr, DecidableEq

/-- Split at blanks and commas. Neither occurs inside an LLVM placeholder. -/
def words (text : List Char) : List (List Char) :=
  let step (c : Char) (acc : List Char × List (List Char)) :=
    if c == ' ' || c == ',' || c == '\t' then
      ([], if acc.1.isEmpty then acc.2 else acc.1 :: acc.2)
    else (c :: acc.1, acc.2)
  let done := text.foldr step ([], [])
  if done.1.isEmpty then done.2 else done.1 :: done.2

/-- `$3` or `${3:q}`. A literal `$$5` is an immediate and is rejected. -/
def placeholder : List Char → Bool
  | '$' :: '{' :: d :: ':' :: m :: ['}'] => d.isDigit && m.isAlpha
  | ['$', d] => d.isDigit
  | _ => false

def segmentOperand : List Char → Bool
  | '%' :: s :: 's' :: ':' :: rest => (s == 'f' || s == 'g') && placeholder rest
  | _ => false

def loadMnemonics : List String := ["movb", "movw", "movl", "movq"]

def scanMnemonics : List String :=
  ["tzcnt", "lzcnt", "popcnt", "bsf", "bsr"].flatMap fun m => [m, m ++ "w", m ++ "l", m ++ "q"]

def testMnemonics : List String := ["bt", "btw", "btl", "btq"]

def kind (template : String) : Option Kind :=
  match words template.toList with
  | [op] =>
    if op == "pause".toList then some .relax
    else if op == "ud2".toList then some .trap
    else none
  | [op, src, dst] =>
    if !placeholder dst then none
    else if loadMnemonics.any (·.toList == op) && segmentOperand src then some .load
    else if scanMnemonics.any (·.toList == op) && placeholder src then some .scan
    else if testMnemonics.any (·.toList == op) && placeholder src then some .test
    else none
  | _ => none

/-- The instructions a recognized template may assemble to. -/
def Encodes : Kind → X86.Instr → Prop
  | .load, i => ∃ sz r src len, i = ⟨.mov sz (.reg r) src, len⟩
  | .scan, i => ∃ op sz r src len, i = ⟨.bitcnt op sz r src, len⟩
  | .relax, i => ∃ len, i = ⟨.hintop .pause, len⟩
  | .test, i => ∃ sz dst off len, i = ⟨.bit .bt sz dst off, len⟩
  | .trap, i => ∃ len, i = ⟨.ud2, len⟩

private theorem scanned (rev : Bool) (sz : X86.Size) (r : X86.GPR) (a next : BitVec 64)
    (s : X86.Cpu) : (X86.bitScanStep rev sz r a next s).mem = s.mem := by
  unfold X86.bitScanStep X86.Cpu.undefBit
  dsimp only
  split <;> rfl

/-- Every encoding preserves x86 memory from every CPU state, faults included. -/
theorem frame {k : Kind} {i : X86.Instr} (encoded : Encodes k i) (s : X86.Cpu) :
    (X86.step i s).mem = s.mem := by
  have halted : ∀ (t : X86.Cpu) e, (t.halt e).mem = t.mem := by
    intro t e
    unfold X86.Cpu.halt
    split <;> rfl
  cases k with
  | load =>
    obtain ⟨sz, r, src, len, rfl⟩ := encoded
    unfold X86.step
    split
    · rfl
    split
    · exact halted _ _
    dsimp only
    split
    · exact halted _ _
    · rfl
  | scan =>
    obtain ⟨op, sz, r, src, len, rfl⟩ := encoded
    unfold X86.step
    split
    · rfl
    split
    · exact halted _ _
    dsimp only
    split
    · exact halted _ _
    · cases op
      case bsf => exact scanned ..
      case bsr => exact scanned ..
      all_goals rfl
  | relax =>
    obtain ⟨len, rfl⟩ := encoded
    unfold X86.step
    split
    · rfl
    split
    · exact halted _ _
    rfl
  | test =>
    obtain ⟨sz, dst, off, len, rfl⟩ := encoded
    unfold X86.step
    split
    · rfl
    split
    · exact halted _ _
    have tail : ∀ (t : X86.Cpu) (f : X86.Flags) (r : BitVec 64),
        ((t.setFlags f).setRip r).mem = t.mem := fun _ _ _ => rfl
    have undefined : ∀ t : X86.Cpu, t.undefBit.2.mem = t.mem := fun t => by
      unfold X86.Cpu.undefBit
      rfl
    cases dst <;> cases off <;> dsimp only <;> (try split) <;>
      (try simp only [halted, tail, undefined])
  | trap =>
    obtain ⟨len, rfl⟩ := encoded
    cases live : s.ms with
    | some e => simp [X86.step, X86.Cpu.stopped, live]
    | none => simp [X86.step, X86.Cpu.stopped, live, halted]

end Solver.Isa.ReadTemplate
