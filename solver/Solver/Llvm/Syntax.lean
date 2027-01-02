/-!
# A compact LLVM IR SSA syntax

Zero-dependency Lean 4 syntax for the subset of LLVM IR produced by `clang -S
-emit-llvm` from Linux kernel translation units.  The surface grammar matches
`extractor/llvm/extract.py` one to one: every function is a list of labelled
basic blocks, and every non-terminator instruction is a single-definition
`instr` over virtual registers (`v%N`, `arg%N`, global `@name`, constant).

The instruction set covers the ops the kernel emitter produces: integer
arithmetic/bitwise (`nsw`/`nuw`/`exact`/`disjoint` flags preserved), `icmp`, `select`,
`zext` (including `nneg`)/`sext`/`trunc`, `getelementptr` (struct/array offsets), `load`/`store`
(with alignment), `alloca`, `phi`, calls (`call`, `call asm`,
`callbr asm`), `switch`, `br`, `ret`, `unreachable`, and aggregate
`extractvalue`/`insertvalue`.
-/
namespace Klean.Llvm

/-- Integer width in bits. -/
abbrev Bits := Nat

/-- SSA value: a virtual register, a function argument, a global symbol, an
integer constant (possibly negative), or `null`/`undef`/`poison`.
`globAddr` is the constant expression `ptrtoint (ptr @name to i64)`. -/
inductive Val where
  | reg (name : String)
  | arg (idx : Nat)
  | glob (name : String)
  | globAddr (name : String)
  | int (bits : Bits) (value : Int)
  | null
  | undef
  | poison
  | unit
  deriving Repr, Inhabited, BEq

/-- Non-pointer type tags kept for width/aggregate reconstruction. -/
inductive Ty where
  | void
  | i (bits : Bits)
  | ptr
  | agg (fields : List Ty)
  | arr (len : Nat) (elem : Ty)
  deriving Repr, Inhabited, BEq

/-- Predicates of `icmp`. -/
inductive IcmpPred where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving Repr, Inhabited, BEq

/-- A comparison of pointers retains the allocation identity even though
the byte offset has the same width as an i64. -/
inductive IcmpType where
  | int (bits : Bits)
  | ptr
  deriving Repr, Inhabited, BEq

/-- Preserve integer-width syntax for existing SSA terms. -/
instance (w : Nat) : OfNat IcmpType w := ⟨.int w⟩
instance : Coe Nat IcmpType := ⟨.int⟩

/-- Width used to read scalar literals. Registers retain their full words. -/
@[simp] def IcmpType.bits : IcmpType → Nat
  | .int w => w
  | .ptr => 64

instance : Coe IcmpType Nat := ⟨IcmpType.bits⟩

/-- Normalize the zero-width fallback without rewriting integer literals
inside SSA terms used by existing loop invariants. -/
@[simp] theorem IcmpType.beq_zero (ty : IcmpType) :
    (ty == 0) = (ty.bits == 0) := by cases ty <;> rfl

/-- Integer binary operations with their optional flags. -/
inductive BinOp where
  | add | sub | mul | and | or | xor | shl | lshr | ashr | udiv | sdiv | urem | srem
  deriving Repr, Inhabited, BEq

/-- Integer operations returning a modular result and an overflow bit. -/
inductive OverflowOp where
  | add | sub | mul
  deriving Repr, Inhabited, BEq

/-- Which arithmetic flags are attached to an operation. -/
structure Flags where
  nsw : Bool := false
  nuw : Bool := false
  exact : Bool := false
  disjoint : Bool := false
  deriving Repr, Inhabited, BEq

/-- One GEP index: its integer type (for signed index arithmetic and stride)
and the indexed value. -/
structure GepStep where
  ty : Ty
  value : Val
  deriving Repr, Inhabited, BEq

/-- A `switch` case: constant value -> target label. -/
structure Case where
  value : Int
  target : String
  deriving Repr, Inhabited, BEq

/-- Call target: named function, asm text, or an indirect register. -/
inductive Callee where
  | fn (name : String)
  | asm (text : String) (sideeffect : Bool)
  | indirect (v : Val)
  deriving Repr, Inhabited, BEq

structure Call where
  callee : Callee
  args : List Val
  ret : Option Ty
  tail : Bool := false
  deriving Repr, Inhabited, BEq

/-- Core SSA instructions.  Every non-terminator writes its result register. -/
inductive Instr where
  | checked (op : OverflowOp) (signed : Bool) (bits : Bits) (lhs rhs : Val)
  | binop (op : BinOp) (flags : Flags) (bits : Bits) (lhs rhs : Val)
  | zext (fromBits toBits : Bits) (v : Val) (nneg : Bool := false)
  | sext (fromBits toBits : Bits) (v : Val)
  | trunc (fromBits toBits : Bits) (v : Val) (flags : Flags := {})
  | icmp (pred : IcmpPred) (ty : IcmpType) (lhs rhs : Val)
  | select (cond : Val) (ty : Ty) (t f : Val)
  | gep (elem : Ty) (base : Val) (steps : List GepStep)
  | load (elem : Ty) (ptr : Val) (align : Nat)
  | store (elem : Ty) (ptr : Val) (value : Val) (align : Nat)
  /-- `countBits` is the declared width of the unsigned element count. -/
  | alloca (elem : Ty) (count : Option Val) (countBits : Bits := 64)
  | phi (ty : Ty) (incoming : List (Val × String))
  | call (c : Call)
  | extractvalue (v : Val) (idx : Nat)
  | insertvalue (v : Val) (insert : Val) (idx : Nat)
  | freeze (ty : Ty) (v : Val)
  | extram (op : String) (bits : Bits) (lhs rhs : Val)
  /-- `icmp samesign` on integers: poison when the operand signs differ. -/
  | icmpSameSign (pred : IcmpPred) (bits : Bits) (lhs rhs : Val)
  /-- `ptrtoint` from a 64-bit integral pointer. Only flat words have a
  modeled integer address; a block-tagged pointer stops the replay. -/
  | ptrtoint (toBits : Bits) (v : Val)
  deriving Repr, Inhabited, BEq

/-- Block terminators. -/
inductive Term where
  | ret (v : Option Val)
  | br (target : String)
  | cbr (cond : Val) (t f : String)
  | switch (v : Val) (default : String) (cases : List Case)
  | callbr (c : Call) (t : String) (others : List String)
  | unreachable
  deriving Repr, Inhabited, BEq

/-- An instruction, with the virtual register it defines (if any). -/
structure Stmt where
  result : Option String
  body : Instr
  deriving Repr, Inhabited, BEq

structure Block where
  label : String
  body : List Stmt
  term : Term
  deriving Repr, Inhabited, BEq

structure Fn where
  name : String
  params : List (String × Ty)
  ret : Ty
  blocks : List Block
  inline : Bool := false
  deriving Repr, Inhabited, BEq

structure Module where
  name : String
  fns : List Fn
  globals : List String
  types : List (String × List Ty)
  deriving Repr, Inhabited, BEq

end Klean.Llvm
