import X86.Semantics

/-! Memory frames for AT&T templates. Bare placeholders can be allocated
to memory. For instructions that can store, require an explicit register
destination or an operand shape that forces one. Assembly correspondence
is a separate obligation. -/
namespace Solver.Isa.ReadTemplate

inductive Kind where
  | load
  | scan
  | relax
  | cmp
  | cmov
  | test | bt | lea | extend | alu | unary | setcc | convert | nop | landing | trap
  deriving Repr, DecidableEq

/-- Split at blanks and commas. Neither occurs inside an LLVM placeholder. -/
def words (text : List Char) : List (List Char) :=
  let step (c : Char) (acc : List Char × List (List Char)) :=
    if c == ' ' || c == ',' || c == '\t' then
      ([], if acc.1.isEmpty then acc.2 else acc.1 :: acc.2)
    else (c :: acc.1, acc.2)
  let done := text.foldr step ([], [])
  if done.1.isEmpty then done.2 else done.1 :: done.2

/-- LLVM escapes line breaks and tabs in extracted assembly. -/
private def separators : List Char → List Char
  | '\\' :: '0' :: 'A' :: cs | '\\' :: '0' :: 'a' :: cs => ';' :: separators cs
  | '\\' :: '0' :: '9' :: cs => ' ' :: separators cs
  | '\n' :: cs => ';' :: separators cs
  | c :: cs => c :: separators cs
  | [] => []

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

/-- The condition a `cmov` mnemonic names, from the condition table. -/
def cmovCond (op : List Char) : Option X86.Cc :=
  (X86.Cc.all.flatMap fun c => c.suffixes.map fun s => (("cmov" ++ s).toList, c))
    |>.find? (·.1 == op) |>.map Prod.snd

private def sized (op : List Char) (bases : List String) : Bool :=
  bases.any fun m => ["", "b", "w", "l", "q"].any fun z => (m ++ z).toList == op

private def gpr : List Char → Bool
  | '%' :: reg =>
    ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp",
     "eax", "ebx", "ecx", "edx", "esi", "edi", "ebp", "esp",
     "ax", "bx", "cx", "dx", "si", "di", "bp", "sp",
     "al", "bl", "cl", "dl", "sil", "dil", "bpl", "spl",
     "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"].any (·.toList == reg)
  | _ => false

def singleKind (ws : List (List Char)) : Option Kind :=
  match ws with
  | [op] =>
    if op == "pause".toList then some .relax
    else if op == "nop".toList then some .nop
    else if op == "endbr64".toList then some .landing
    else if op == "ud2".toList then some .trap
    else if ["cbw", "cwde", "cdqe", "cwd", "cdq", "cqo", "cltd", "cqto", "cltq"].any
        (·.toList == op) then some .convert
    else none
  | [op, dst] =>
    if !gpr dst then none
    else if sized op ["neg", "not", "inc", "dec"] then some .unary
    else if X86.Cc.all.any (fun c => c.setSpellings.any (·.toList == op)) then some .setcc
    else none
  | [op, src, dst] =>
    let input := placeholder src || gpr src
    let reg := gpr dst
    if !(placeholder dst || reg) then none
    else if loadMnemonics.any (·.toList == op) && (segmentOperand src || (reg && input)) then some .load
    else if scanMnemonics.any (·.toList == op) && input then some .scan
    else if cmpMnemonics.any (·.toList == op) && input then some .cmp
    else if ["bt", "btw", "btl", "btq"].any (·.toList == op) && input then some .bt
    else if sized op ["test"] && input then some .test
    else if ["lea", "leal", "leaq"].any (·.toList == op) &&
        (input || ["0(%rip)", "(%rip)", "${1:c}(%rip)"].any (·.toList == src)) then some .lea
    else if ["movzbw", "movzbl", "movzbq", "movzwl", "movzwq", "movsbw", "movsbl",
        "movsbq", "movswl", "movswq", "movslq"].any (·.toList == op) && input then some .extend
    else if reg && input && sized op ["and", "or", "xor", "add", "sub", "adc", "sbb"] then some .alu
    else if input && (cmovCond op).isSome then some .cmov
    else none
  | _ => none

/-- Recognize a template as the kinds of its `;`-separated instructions. -/
def kind (template : String) : Option (List Kind) :=
  (segments (separators template.toList)).foldr (fun seg acc => match singleKind (words seg), acc with
    | some k, some ks => some (k :: ks)
    | _, _ => none) (some [])

/-- The instructions a recognized template may assemble to. -/
def Encodes : Kind → X86.Instr → Prop
  | .load, i => ∃ sz r src len, i = ⟨.mov sz (.reg r) src, len⟩
  | .scan, i => ∃ op sz r src len, i = ⟨.bitcnt op sz r src, len⟩
  | .relax, i => ∃ len, i = ⟨.hintop .pause, len⟩
  | .cmp, i => ∃ sz dst src len, i = ⟨.bin .cmp sz dst src, len⟩
  | .cmov, i => ∃ c sz dst src len, i = ⟨.cmov c sz dst src, len⟩
  | .test, i => ∃ sz dst src len, i = ⟨.bin .test sz dst src, len⟩
  | .bt, i => ∃ sz dst src len, i = ⟨.bit .bt sz dst src, len⟩
  | .lea, i => ∃ sz dst ea len, i = ⟨.lea sz dst ea, len⟩
  | .extend, i => ∃ op sz small dst src len, i = ⟨.movx op sz small dst src, len⟩
  | .alu, i => ∃ op sz dst src len, i = ⟨.bin op sz (.reg dst) src, len⟩
  | .unary, i => ∃ op sz dst len, i = ⟨.un op sz (.reg dst), len⟩
  | .setcc, i => ∃ c dst len, i = ⟨.setcc c (.reg dst), len⟩
  | .convert, i => ∃ op len, i = ⟨.cext op, len⟩
  | .nop, i => ∃ src len, i = ⟨.nop src, len⟩
  | .landing, i => ∃ len, i = ⟨.endbr64, len⟩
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
  | .test => ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | .bt => ⟨.bit .bt .q (.reg .rax) (.reg .rax), 4⟩
  | .lea => ⟨.lea .q .rax {}, 8⟩
  | .extend => ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩
  | .alu => ⟨.bin .xor .q (.reg .rax) (.reg .rax), 3⟩
  | .unary => ⟨.un .neg .q (.reg .rax), 3⟩
  | .setcc => ⟨.setcc .e (.reg .rax), 3⟩
  | .convert => ⟨.cext .cdq, 1⟩
  | .nop => ⟨.nop none, 1⟩
  | .landing => ⟨.endbr64, 4⟩
  | .trap => ⟨.ud2, 2⟩

theorem witness_encodes (k : Kind) : Encodes k (witness k) := by
  cases k <;> first
    | exact ⟨_, rfl⟩
    | exact ⟨_, _, rfl⟩
    | exact ⟨_, _, _, rfl⟩
    | exact ⟨_, _, _, _, rfl⟩
    | exact ⟨_, _, _, _, _, rfl⟩
    | exact ⟨_, _, _, _, _, _, rfl⟩

theorem EncodesList_witness (ks : List Kind) : EncodesList ks (ks.map witness) := by
  induction ks with
  | nil => exact trivial
  | cons k ks ih => exact ⟨witness_encodes k, ih⟩

private theorem scanned (rev : Bool) (sz : X86.Size) (r : X86.GPR) (a next : BitVec 64)
    (s : X86.Cpu) : (X86.bitScanStep rev sz r a next s).mem = s.mem := by
  unfold X86.bitScanStep X86.Cpu.undefBit
  dsimp only
  split <;> rfl

set_option maxHeartbeats 1000000 in
/-- Every encoding preserves x86 memory from every CPU state, faults included. -/
theorem frame {k : Kind} {i : X86.Instr} (encoded : Encodes k i) (s : X86.Cpu) :
    (X86.step i s).mem = s.mem := by
  have halted : ∀ (t : X86.Cpu) e, (t.halt e).mem = t.mem := by
    intro t e
    unfold X86.Cpu.halt
    split <;> rfl
  by_cases stop : s.stopped
  · simp only [X86.step, stop, ite_true]
  by_cases illegal : i.op.lockIllegal
  · simp only [X86.step, stop, illegal, Bool.false_eq_true, ite_false, ite_true]
    exact halted _ _
  simp only [X86.step, stop, illegal, Bool.false_eq_true, ite_false]
  cases k with
  | load | cmp | test =>
    obtain ⟨_, _, _, _, rfl⟩ := encoded
    all_goals dsimp only; split <;> first | exact halted _ _ | rfl
  | scan =>
    obtain ⟨op, sz, r, src, len, rfl⟩ := encoded
    dsimp only
    split
    · exact halted _ _
    · cases op
      case bsf => exact scanned ..
      case bsr => exact scanned ..
      all_goals rfl
  | bt =>
    obtain ⟨_, dst, src, _, rfl⟩ := encoded
    cases dst <;> cases src
    case mem.reg => dsimp only; split <;> first | exact halted _ _ | rfl
    all_goals rfl
  | alu => obtain ⟨op, _, _, _, _, rfl⟩ := encoded; cases op <;> rfl
  | unary => obtain ⟨op, _, _, _, rfl⟩ := encoded; cases op <;> rfl
  | convert => obtain ⟨op, _, rfl⟩ := encoded; cases op <;> rfl
  | trap => obtain ⟨_, rfl⟩ := encoded; exact halted _ _
  | relax | landing => obtain ⟨_, rfl⟩ := encoded; rfl
  | nop => obtain ⟨_, _, rfl⟩ := encoded; rfl
  | setcc => obtain ⟨_, _, _, rfl⟩ := encoded; rfl
  | lea => obtain ⟨_, _, _, _, rfl⟩ := encoded; rfl
  | cmov => obtain ⟨_, _, _, _, _, rfl⟩ := encoded; rfl
  | extend => obtain ⟨_, _, _, _, _, _, rfl⟩ := encoded; rfl

end Solver.Isa.ReadTemplate
