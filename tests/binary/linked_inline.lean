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
