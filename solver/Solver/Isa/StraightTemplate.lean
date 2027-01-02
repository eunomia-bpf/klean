/-! x86-64 inline assembly templates in which no listed instruction transfers
control or repeats. A template is read from the text LLVM keeps, where `\0A`
ends a line and `\09` is a blank. Every instruction must start with a listed
mnemonic, optionally after `lock`, so jumps, calls, returns, `rep`, labels and
assembler directives are rejected. Operands are not inspected.

The check is syntactic. It says nothing about the bytes that the assembler, or
later patching, puts in the linked image. -/
namespace Solver.Isa.StraightTemplate

def unescape : List Char → List Char
  | '\\' :: '0' :: 'A' :: rest => '\n' :: unescape rest
  | '\\' :: '0' :: '9' :: rest => ' ' :: unescape rest
  | c :: rest => c :: unescape rest
  | [] => []

def split (p : Char → Bool) (text : List Char) : List (List Char) :=
  let step (c : Char) (acc : List Char × List (List Char)) :=
    if p c then ([], acc.1 :: acc.2) else (c :: acc.1, acc.2)
  let done := text.foldr step ([], [])
  done.1 :: done.2

/-- One entry per instruction, with comments removed. -/
def instructions (template : String) : List (List (List Char)) :=
  (split (· == '\n') (unescape template.toList)).flatMap fun line =>
    (split (· == ';') (line.takeWhile (· != '#'))).map fun part =>
      (split (fun c => c == ' ' || c == '\t') part).filter (!·.isEmpty)

/-- Mnemonics that may carry an operand size suffix. -/
def sized : List String :=
  ["mov", "lea", "add", "adc", "sub", "sbb", "and", "or", "xor", "inc", "dec", "neg", "not",
   "cmp", "test", "shl", "shr", "sar", "xadd", "xchg", "cmpxchg", "bt", "bts", "btr", "btc",
   "bsf", "bsr", "tzcnt", "lzcnt", "popcnt", "push", "pop", "pushf", "popf"]

def exact : List String :=
  ["sti", "cli", "pause", "mfence", "lfence", "sfence", "cmpxchg8b", "cmpxchg16b",
   "sete", "setne", "setz", "setnz", "sets", "setns", "setc", "setnc", "seta", "setae",
   "setb", "setbe", "setl", "setle", "setg", "setge", "seto", "setno"]

def mnemonics : List (List Char) :=
  (sized.flatMap fun m => [m, m ++ "b", m ++ "w", m ++ "l", m ++ "q"]).map String.toList ++
    exact.map String.toList

def listed : List (List Char) → Bool
  | [] => true
  | head :: rest =>
    if head == "lock".toList then rest.head?.all mnemonics.contains
    else mnemonics.contains head

def straight (template : String) : Bool := (instructions template).all listed

end Solver.Isa.StraightTemplate
