import Solver.EndToEnd.LinkedInline
import Solver.Isa.ScalarTemplate

/-! A backwards RIP displacement, arithmetic flags, and mismatched
allocations at an inline cutpoint. -/
open Solver.Binary Solver.EndToEnd.LinkedInline

private def decrement : EnvSpec.Asm.Site :=
  ⟨"entry", 0, some "%1", false, [], "x86_64-unknown-linux-gnu", .unknown,
    "decq %gs:$0", ["sideeffect"], "=*m,={@cce},*m,~{memory},~{dirflag},~{fpsr},~{flags}",
    ["memory", "dirflag", "fpsr", "flags"], "i8",
    ["ptr nonnull elementtype(i64) @v", "ptr nonnull elementtype(i64) @v"]⟩

private def binding : Binding :=
  ⟨[⟨"unit.c", "f", decrement⟩], ⟨[102], 1, 2, 4096, 16⟩, ⟨[118], 1, 3, 4088, 8⟩,
    "v", .gs, .q, .dec, true, ⟨4096, [0x65, 0x48, 0xff, 0x0d, 0xf0, 0xff, 0xff, 0xff]⟩⟩

example : binding.shape = true := by decide +kernel
example : decode binding.code.bytes = some (.user binding.op) := by decide +kernel
example : decode binding.code.bytes ≠ some (.user { binding with family := .inc }.op) := by
  decide +kernel
example : decode binding.code.bytes ≠ some (.user { binding with code.pc := 4097 }.op) := by
  decide +kernel
example : { binding with family := .inc }.shape = false := by decide +kernel
example : { binding with width := .d }.shape = false := by decide +kernel
example : binding.accepts ⟨"unit.c", "f", { decrement with signature := "void" }⟩ = false := by
  decide +kernel
example : binding.accepts ⟨"unit.c", "f", { decrement with
    operands := ["ptr nonnull elementtype(i64) @v", "ptr nonnull elementtype(i64) @w"] }⟩ = false := by
  decide +kernel
example : binding.accepts ⟨"unit.c", "f", { decrement with
    constraints := "=*m,={@ccne},*m,~{memory},~{dirflag},~{fpsr},~{flags}" }⟩ = false := by
  decide +kernel

-- REX.R selects r9d. Dropping the prefix changes both the register and
-- the RIP used to resolve the displacement.
private def read32 : Binding :=
  { binding with
    width := .d
    family := .mov .r9
    obj.size := 4
    code.bytes := [0x65, 0x44, 0x8b, 0x0d, 0xf0, 0xff, 0xff, 0xff] }

example : decode read32.code.bytes = some (.user read32.op) := by decide +kernel
example : decode read32.code.bytes ≠ some (.user { read32 with seg := .fs }.op) := by
  decide +kernel
example : decode read32.code.bytes ≠ some (.user { read32 with family := .mov .rcx }.op) := by
  decide +kernel
example : decode [0x65, 0x8b, 0x0d, 0xf0, 0xff, 0xff, 0xff] ≠ some (.user read32.op) := by
  decide +kernel

open Solver.EndToEnd.LinkedAtomic (parseLock)

private def xaddSite : EnvSpec.Asm.Site :=
  ⟨"entry", 0, some "%1", false, [], "x86_64-unknown-linux-gnu", .x86LockXadd,
    "lock xaddl $0, $1", ["sideeffect"],
    "=r,=*m,0,*m,~{memory},~{cc},~{dirflag},~{fpsr},~{flags}",
    ["memory", "cc", "dirflag", "fpsr", "flags"], "i32",
    ["ptr elementtype(i32) %p", "i32 1", "ptr elementtype(i32) %p"]⟩

private def matchesLock (bytes : List UInt8) (site : EnvSpec.Asm.Site) : Bool :=
  let b : Solver.EndToEnd.LinkedAtomic.Binding :=
    ⟨[⟨"unit.c", "f", site⟩], binding.fn, ⟨4096, bytes⟩⟩
  (parseLock bytes).any b.matches

private def xadd : List UInt8 := [0xf0, 0x0f, 0xc1, 0x43, 0x28]

example : matchesLock xadd xaddSite = true := by decide +kernel
example : matchesLock [0xf0, 0x48, 0x0f, 0xc1, 0x43, 0x28] xaddSite = false := by decide +kernel
example : matchesLock [0xf0, 0x0f, 0xb1, 0x43, 0x28] xaddSite = false := by decide +kernel
example : matchesLock xadd { xaddSite with
    operands := ["ptr elementtype(i32) %p", "i32 1", "ptr elementtype(i32) %q"] } = false := by
  decide +kernel
example : (parseLock xadd.tail).isNone := by decide +kernel
example : (parseLock (xadd ++ [0x90])).isNone := by decide +kernel
example : (parseLock [0xf0, 0x0f, 0xc1, 0xc3]).isNone := by decide +kernel
-- XADD must not overwrite an address register before the store.
example : matchesLock [0xf0, 0x0f, 0xc1, 0x00] xaddSite = false := by decide +kernel
example : matchesLock [0xf0, 0x0f, 0xc1, 0x04, 0x43] xaddSite = false := by decide +kernel

private def lockedOp (bs : List UInt8) : Option X86.Instr :=
  (parseLock bs).map (·.instr bs.length)

example : lockedOp [0xf0, 0x4c, 0x0f, 0xb1, 0x0b] =
    some ⟨.cmpxchg .q (.mem { base := some .rbx, lock := true }) .r9, 5⟩ := by decide +kernel
example : lockedOp [0xf0, 0x48, 0x0f, 0xb1, 0x0b] ≠
    some ⟨.cmpxchg .q (.mem { base := some .rbx, lock := true }) .r9, 5⟩ := by decide +kernel
example : lockedOp [0xf0, 0xff, 0x03] =
    some ⟨.un .inc .d (.mem { base := some .rbx, lock := true }), 3⟩ := by decide +kernel
example : lockedOp [0xf0, 0x48, 0xff, 0x4b, 0x08] =
    some ⟨.un .dec .q (.mem { base := some .rbx, disp := 8, lock := true }), 5⟩ := by decide +kernel
example : lockedOp [0xf0, 0x48, 0x0f, 0xba, 0x2b, 63] =
    some ⟨.bit .bts .q (.mem { base := some .rbx, lock := true }) (.imm 63), 6⟩ := by decide +kernel
example : lockedOp [0xf0, 0x48, 0x0f, 0xba, 0x33, 0] =
    some ⟨.bit .btr .q (.mem { base := some .rbx, lock := true }) (.imm 0), 6⟩ := by decide +kernel
example : (parseLock [0xf0, 0x48, 0x0f, 0xba, 0x2b, 64]).isNone := by decide +kernel
example : (parseLock [0xf0, 0x48, 0x0f, 0xba, 0x23, 1]).isNone := by decide +kernel

private def swapSite : EnvSpec.Asm.Site :=
  { xaddSite with kind := .unknown, text := "xchgl $0, $1" }

private def addSite : EnvSpec.Asm.Site :=
  { xaddSite with
    kind := .x86LockRmw, text := "lock addl $1, $0",
    result := none, signature := "void", constraints := "=*m,ir,*m,~{memory},~{dirflag},~{fpsr},~{flags}",
    clobbers := ["memory", "dirflag", "fpsr", "flags"] }

private def stackSite : EnvSpec.Asm.Site :=
  { xaddSite with
    kind := .x86LockRmw, text := "lock addl $$0,-4(%rsp)", operands := [],
    result := none, signature := "void", constraints := "~{memory},~{cc},~{dirflag},~{fpsr},~{flags}" }

example : matchesLock [0x87, 0x03] swapSite = true := by decide +kernel
example : matchesLock [0x89, 0x03] swapSite = false := by decide +kernel
example : matchesLock [0x48, 0x87, 0x03] swapSite = false := by decide +kernel
example : matchesLock [0x87, 0x03] { swapSite with
    operands := ["ptr elementtype(i32) %p", "i32 1", "ptr elementtype(i32) %q"] } = false := by
  decide +kernel
example : matchesLock [0xf0, 0x83, 0x03, 1] addSite = true := by decide +kernel
example : matchesLock [0xf0, 0x83, 0x03, 1] { addSite with
    text := "lock addl $2, $0", result := some "%s", signature := "i8",
    constraints := "=*m,={@ccs},er,*m,~{memory},~{dirflag},~{fpsr},~{flags}" } = true := by
  decide +kernel
example : matchesLock [0xf0, 0x83, 0x2b, 1] { addSite with
    text := "lock subl $2, $0", result := some "%z", signature := "i8",
    constraints := "=*m,={@cce},er,*m,~{memory},~{dirflag},~{fpsr},~{flags}" } = true := by
  decide +kernel
example : matchesLock [0xf0, 0x83, 0x03, 2] addSite = false := by decide +kernel
example : matchesLock [0xf0, 0x83, 0x2b, 1] addSite = false := by decide +kernel
example : matchesLock [0xf0, 0x83, 0x2b, 1] { addSite with text := "lock subl $1, $0" } = true := by
  decide +kernel
example : matchesLock [0xf0, 0x83, 0x44, 0x24, 0xfc, 0] stackSite = true := by decide +kernel
example : matchesLock [0xf0, 0x83, 0x44, 0x24, 0xf8, 0] stackSite = false := by decide +kernel
example : matchesLock [0xf0, 0x83, 0x44, 0x24, 0xfc, 1] stackSite = false := by decide +kernel

private def entry : X86.Cpu :=
  (({ rip := 4096 } : X86.Cpu).setReg .q .rsp 128).setReg .q .rax 7 |>.writeMem .d 0 9

private def afterUpdate (bytes : List UInt8) : X86.Cpu :=
  match parseLock bytes with
  | some a => a.kind.result a.width a.ea bytes.length entry
  | none => entry

example : (afterUpdate [0x87, 0x03]).readMem .d 0 = 7 ∧
    (afterUpdate [0x87, 0x03]).getReg .q .rax = 9 := by decide +kernel
example : (afterUpdate [0xf0, 0x01, 0x03]).readMem .d 0 = 16 := by decide +kernel
example : (afterUpdate [0xf0, 0x29, 0x03]).readMem .d 0 = 2 := by decide +kernel

private def nearCall : Solver.EndToEnd.LinkedCall.Binding :=
  ⟨[⟨"unit.c", "f", { decrement with
      text := "call g", signature := "i64",
      constraints := "={rsp},{rsp},~{dirflag},~{fpsr},~{flags}",
      clobbers := ["dirflag", "fpsr", "flags"], operands := ["i64 %sp"] }⟩],
    binding.fn, ⟨4096, [0xe8, 0xeb, 0xff, 0xff, 0xff]⟩, ⟨[103], 1, 3, 4080, 1⟩, "g"⟩

example : nearCall.shape = true := by decide +kernel
example : { nearCall with target := "h" }.shape = false := by decide +kernel
example : decode nearCall.code.bytes = some (.user nearCall.op) := by decide +kernel
example : decode nearCall.code.bytes ≠ some (.user { nearCall with callee.addr := 4081 }.op) := by
  decide +kernel
example : decode [0xe9, 0xeb, 0xff, 0xff, 0xff] ≠ some (.user nearCall.op) := by decide +kernel
example : (nearCall.result entry).readMem .q 120 = 4101 ∧
    (nearCall.result entry).getReg .q .rsp = 120 ∧ (nearCall.result entry).rip = 4080 := by
  decide +kernel

open Solver.Isa.ScalarTemplate
example : shortDecode [0x64, 0x67, 0x66, 0x89, 7] = some .store := by decide +kernel
example : shortDecode [0x64, 0x67, 0x66, 0x8b, 7] ≠ some .store := by decide +kernel
example : shortDecode [0x67, 0x66, 0x0f, 0xba, 0x2f, 32] = none := by decide +kernel
example : shortDecode [0x67, 0x8e, 0x27] = none := by decide +kernel
example : shortDecode [0xfa] = none := by decide +kernel
example : padding 64 6 = 0 ∧ padding 65 6 = 63 := by decide +kernel

open Solver.EndToEnd.LinkedSpecial (parseAction Action)
open Solver.Isa.LockedAtomic (bitResult)

-- Signed bit -1 selects bit 7 of the preceding byte. The carry comes
-- from the entry value, including when the destination bit is cleared.
private def bitEntry : X86.Cpu :=
  (entry.setReg .q .rax 1).setReg .q .rcx (-1)

private def setBit := bitResult true { base := some .rax } .rcx 4 bitEntry
private def resetBit := bitResult false { base := some .rax, lock := true } .rcx 5 setBit
private def badBit := bitResult true { base := some .rax } .rcx 4
  (bitEntry.setReg .q .rax 0x800000000001)

example : setBit.readMem .b 0 = 137 ∧ setBit.flags.cf = false ∧ setBit.rip = 4100 := by
  decide +kernel
example : resetBit.readMem .b 0 = 9 ∧ resetBit.flags.cf = true ∧ resetBit.rip = 4105 := by
  decide +kernel
example : badBit.stopped = true ∧ badBit.rip = 4096 := by decide +kernel
example : parseAction [0xf0, 0x48, 0x0f, 0xb3, 8] =
    some (.update false { base := some .rax, lock := true } .rcx) := by decide +kernel
example : parseAction [0x48, 0x0f, 0xab, 8] =
    some (.update true { base := some .rax } .rcx) := by decide +kernel
example : (Action.fault.result 2 entry).stopped = true ∧
    (Action.fault.result 2 entry).rip = 4096 ∧ (Action.relax.result 2 entry).rip = 4098 := by
  decide +kernel

private def strings : X86.Cpu :=
  (entry.setReg .q .rcx 2).setReg .q .rdi 8

private def observe (o : Outcome) : Nat × Nat × Nat × Nat :=
  let view := fun (tag : Nat) (c : X86.Cpu) =>
    (tag, c.rip.toNat, (c.regs.get .rcx).toNat, (c.readMem .b 8).toNat)
  match o with
  | .restart c => view 0 c
  | .complete c => view 1 c
  | .fault c => view 2 c

private def permit (_ : X86.Val) := true
private def deny (_ : X86.Val) := false

example : observe (attempt false permit permit strings) = (0, 4096, 1, 9) := by decide +kernel
example : observe (attempt true deny permit strings) = (0, 4096, 1, 7) := by decide +kernel
example : observe (attempt false deny permit strings) = (2, 4101, 2, 0) := by decide +kernel
example : observe (attempt true permit deny (fillByte strings)) = (2, 4101, 1, 7) := by decide +kernel
example : observe (attempt false deny deny entry) = (1, 4101, 0, 0) := by decide +kernel
