import Solver.EndToEnd.LinkedWrites

/-! LOCK, XCHG, XADD and CMPXCHG in straight-line store ranges. -/
open X86 Solver.Binary Solver.EndToEnd.LinkedWrites

def is (bs : List UInt8) (op : Op) : Bool :=
  decide (decode bs = some (.user ⟨op, bs.length⟩))

def atomic : Ea := {base := some .rdi, lock := true}

-- LOCK before REX, and on either side of a segment or operand-size prefix.
#guard is [0xf0, 0x48, 0x0f, 0xb1, 0x0f] (.cmpxchg .q (.mem atomic) .rcx)
#guard is [0xf0, 0x0f, 0xc0, 0x0f] (.xadd .b (.mem atomic) .rcx)
#guard is [0x66, 0xf0, 0x0f, 0xc1, 0x0f] (.xadd .w (.mem atomic) .rcx)
#guard is [0xf0, 0x66, 0x0f, 0xc1, 0x0f] (.xadd .w (.mem atomic) .rcx)
#guard is [0x65, 0xf0, 0xff, 0x07] (.un .inc .d (.mem {atomic with seg := some .gs}))
#guard is [0xf0, 0x65, 0xff, 0x07] (.un .inc .d (.mem {atomic with seg := some .gs}))
#guard is [0x87, 0x0f] (.xchg .d (.mem {base := some .rdi}) (.reg .rcx))
#guard is [0x86, 0x27] (.xchg .b (.mem {base := some .rdi}) (.reg .rax true))

-- #UD forms: register destination, CMP, MOV, a repeated LOCK.
#guard (decode [0xf0, 0x48, 0x01, 0xc8]).isNone
#guard (decode [0xf0, 0x39, 0x07]).isNone
#guard (decode [0xf0, 0x89, 0x07]).isNone
#guard (decode [0xf0, 0xf0, 0xff, 0x07]).isNone
-- AH as a CMPXCHG or XADD source has no representation in the ISA model.
#guard (decode [0x0f, 0xb0, 0x27]).isNone
#guard (decode [0x0f, 0xc0, 0x27]).isNone

def stores (body : List (List UInt8)) : Option (List Nat) :=
  (propose 0x1000 body).map widths

#guard stores [[0xf0, 0x48, 0x0f, 0xb1, 0x0f], [0xc3]] = some [8]
#guard stores [[0xf0, 0x0f, 0xc1, 0x07], [0xc3]] = some [4]
#guard stores [[0x48, 0x87, 0x07], [0xc3]] = some [8]
-- The XADD source also addresses the destination.
#guard (stores [[0x48, 0x0f, 0xc1, 0x3f], [0xc3]]).isNone
#guard (stores [[0x48, 0x0f, 0xc1, 0x04, 0x07], [0xc3]]).isNone

private def start : Cpu :=
  {regs := (({} : Cpu).regs.set .rdi 0x2000).set .rcx 5, rip := 0x1000}

/-- A failed compare changes no byte and a successful one stores the source. -/
def afterCompare (acc : Val) : Val :=
  let c := {start with regs := start.regs.set .rax acc}
  ((Action.store .q atomic (.compareExchange .rcx)).run 5 c).mem.readSize .q 0x2000

#guard afterCompare 0 = 5
#guard afterCompare 1 = 0
