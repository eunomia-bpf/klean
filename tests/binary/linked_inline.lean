import Solver.EndToEnd.LinkedInline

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
