import X86.Semantics

/-! x86-64 inline assembly templates whose instructions cannot store to
memory. A template is a `;`-separated sequence of instructions; each one is
recognized from its mnemonic and operand shapes, so the result does not
depend on the symbols or registers substituted into it.

A segment-relative first operand is a memory operand. No `mov` has two of
those, and the bit-counting group only writes a register, so every encoding of
a recognized template has a register destination. A `cmp` writes only flags
and a `cmov` writes only its register destination, so both preserve memory
whatever their source operands are. BT writes only flags, whatever its
operands are, and `ud2` faults. -/
namespace Solver.Isa.ReadTemplate

inductive Kind where
  | load
  | scan
  | relax
  | cmp
  | cmov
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

/-- Split at `;`. Empty segments are kept, so a leading, trailing or doubled
separator is rejected by the per-instruction recognition below. -/
def segments (text : List Char) : List (List Char) :=
  let step (c : Char) (acc : List Char × List (List Char)) :=
    if c == ';' then ([], acc.1 :: acc.2) else (c :: acc.1, acc.2)
  let done := text.foldr step ([], [])
  done.1 :: done.2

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

def cmpMnemonics : List String := ["cmp", "cmpb", "cmpw", "cmpl", "cmpq"]

def testMnemonics : List String := ["bt", "btw", "btl", "btq"]

/-- The condition a `cmov` mnemonic names, from the condition table. -/
def cmovCond (op : List Char) : Option X86.Cc :=
  (X86.Cc.all.flatMap fun c => c.suffixes.map fun s => (("cmov" ++ s).toList, c))
    |>.find? (·.1 == op) |>.map Prod.snd

/-- Recognize one instruction's words. -/
def singleKind (ws : List (List Char)) : Option Kind :=
  match ws with
  | [op] => if op == "pause".toList then some .relax
            else if op == "ud2".toList then some .trap else none
  | [op, src, dst] =>
    if !placeholder dst then none
    else if loadMnemonics.any (·.toList == op) && segmentOperand src then some .load
    else if scanMnemonics.any (·.toList == op) && placeholder src then some .scan
    else if cmpMnemonics.any (·.toList == op) && placeholder src then some .cmp
    else if (cmovCond op).isSome && placeholder src then some .cmov
    else if testMnemonics.any (·.toList == op) && placeholder src then some .test
    else none
  | _ => none

/-- Recognize a template as the kinds of its `;`-separated instructions. -/
def kind (template : String) : Option (List Kind) :=
  (segments template.toList).foldr (fun seg acc => match singleKind (words seg), acc with
    | some k, some ks => some (k :: ks)
    | _, _ => none) (some [])

/-- The instructions a recognized template may assemble to. -/
def Encodes : Kind → X86.Instr → Prop
  | .load, i => ∃ sz r src len, i = ⟨.mov sz (.reg r) src, len⟩
  | .scan, i => ∃ op sz r src len, i = ⟨.bitcnt op sz r src, len⟩
  | .relax, i => ∃ len, i = ⟨.hintop .pause, len⟩
  | .cmp, i => ∃ sz dst src len, i = ⟨.bin .cmp sz dst src, len⟩
  | .cmov, i => ∃ c sz dst src len, i = ⟨.cmov c sz dst src, len⟩
  | .test, i => ∃ sz dst off len, i = ⟨.bit .bt sz dst off, len⟩
  | .trap, i => ∃ len, i = ⟨.ud2, len⟩

/-- The instruction sequences a recognized template may assemble to. -/
def EncodesList : List Kind → List X86.Instr → Prop
  | [], [] => True
  | k :: ks, i :: is => Encodes k i ∧ EncodesList ks is
  | _, _ => False

/-- One representative encoding of each kind. -/
def witness : Kind → X86.Instr
  | .load => ⟨.mov .q (.reg .rax) (.reg .rax), 0⟩
  | .scan => ⟨.bitcnt .bsf .q .rax (.reg .rax), 0⟩
  | .relax => ⟨.hintop .pause, 0⟩
  | .cmp => ⟨.bin .cmp .q (.reg .rax) (.reg .rax), 0⟩
  | .cmov => ⟨.cmov .e .q .rax (.reg .rax), 0⟩
  | .test => ⟨.bit .bt .q (.reg .rax) (.reg .rax), 0⟩
  | .trap => ⟨.ud2, 0⟩

theorem witness_encodes (k : Kind) : Encodes k (witness k) := by
  cases k
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, _, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, rfl⟩

theorem EncodesList_witness (ks : List Kind) : EncodesList ks (ks.map witness) := by
  induction ks with
  | nil => exact trivial
  | cons k ks ih => exact ⟨witness_encodes k, ih⟩

private theorem scanned (rev : Bool) (sz : X86.Size) (r : X86.GPR) (a next : BitVec 64)
    (s : X86.Cpu) : (X86.bitScanStep rev sz r a next s).mem = s.mem := by
  unfold X86.bitScanStep X86.Cpu.undefBit
  dsimp only
  split <;> rfl

/-- `BT` never writes memory: the memory-base/register-offset arm faults or
only reads one byte, and every other arm ends in `setRip` after flag and
oracle draws. Kept apart from `frame` so the operand-shape case analysis
has its own heartbeat budget. -/
private theorem bit_test_mem {sz : X86.Size} {dst off : X86.Operand} {len : Nat}
    (s : X86.Cpu) : (X86.step ⟨.bit .bt sz dst off, len⟩ s).mem = s.mem := by
  have halted : ∀ (t : X86.Cpu) e, (t.halt e).mem = t.mem := by
    intro t e; unfold X86.Cpu.halt; cases t.ms <;> rfl
  simp only [X86.step, X86.Cpu.stopped]
  split
  · rfl
  · split
    · exact halted _ _
    · -- The match on `.bit` reduces only after the operand shapes are
      -- known. The memory-base/register-offset arm is the only one with
      -- a conditional fault; the rest end in `setRip` after flag and
      -- oracle draws, whose `mem` frame lemmas close them without
      -- unfolding the address computation.
      cases dst with
      | reg r h8 =>
          cases off <;> dsimp only <;>
            simp only [X86.Cpu.undefBit_mem, X86.Cpu.setFlags_mem, X86.Cpu.setRip_mem]
      | imm _ =>
          cases off <;> dsimp only <;>
            simp only [X86.Cpu.undefBit_mem, X86.Cpu.setFlags_mem, X86.Cpu.setRip_mem]
      | mem ea =>
          cases off with
          | reg r h8 =>
              dsimp only
              split
              · exact halted _ _
              · simp only [X86.Cpu.undefBit_mem, X86.Cpu.setFlags_mem, X86.Cpu.setRip_mem]
          | _ =>
              dsimp only <;>
                simp only [X86.Cpu.undefBit_mem, X86.Cpu.setFlags_mem, X86.Cpu.setRip_mem]

/-- `UD2` only faults, which preserves memory. -/
private theorem ud2_mem {len : Nat} (s : X86.Cpu) :
    (X86.step ⟨.ud2, len⟩ s).mem = s.mem := by
  unfold X86.step
  by_cases hstop : s.stopped
  · simp only [hstop, ite_true]
  · simp only [hstop]
    by_cases hlock : X86.Op.lockIllegal (.ud2 : X86.Op)
    · simp only [hlock, ite_true]
      unfold X86.Cpu.halt; cases s.ms <;> rfl
    · simp only [hlock, Bool.false_eq_true, ite_false]
      unfold X86.Cpu.halt; cases s.ms <;> rfl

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
  | cmp =>
    obtain ⟨sz, dst, src, len, rfl⟩ := encoded
    unfold X86.step
    split
    · rfl
    split
    · exact halted _ _
    dsimp only
    split
    · exact halted _ _
    · rfl
  | cmov =>
    obtain ⟨c, sz, dst, src, len, rfl⟩ := encoded
    unfold X86.step
    by_cases hstop : s.stopped
    · simp only [hstop, ite_true]
    · simp only [hstop]
      by_cases hlock : X86.Op.lockIllegal (.cmov c sz dst src)
      · simp only [hlock, ite_true]
        exact halted _ _
      · simp only [hlock, Bool.false_eq_true, ite_false]
        rw [X86.Cpu.setRip_mem, X86.Cpu.setReg_mem]
  | test => obtain ⟨_, _, _, _, rfl⟩ := encoded; exact bit_test_mem s
  | trap => obtain ⟨_, rfl⟩ := encoded; exact ud2_mem s

end Solver.Isa.ReadTemplate
