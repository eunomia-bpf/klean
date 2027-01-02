import Solver.EndToEnd.AsmReadOnly

open Klean.Llvm Solver.Isa Solver.EndToEnd

private def calls (template : String) : Fn :=
  { name := "calls", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := some "v",
                   body := .call { callee := .asm template true, args := [], ret := some (.i 64) } }],
        term := .ret none }] }

theorem load_excludes : ReadOnly.VerifiedTemplates (calls "movq %gs:${1:a}, $0") :=
  ReadOnly.verifiedTemplates (by decide +kernel)

theorem scan_excludes : ReadOnly.VerifiedTemplates (calls "tzcnt $1,$0") :=
  ReadOnly.verifiedTemplates (by decide +kernel)

theorem cmp_cmov_excludes :
    ReadOnly.VerifiedTemplates (calls "cmp $2, $1; cmove $3, $0") :=
  ReadOnly.verifiedTemplates (by decide +kernel)

theorem load_scan_excludes :
    ReadOnly.VerifiedTemplates (calls "movq %gs:$1, $0; tzcnt $2, $1") :=
  ReadOnly.verifiedTemplates (by decide +kernel)

example : ReadTemplate.kind "movl %gs:$1, $0" = some [.load] := by decide +kernel
example : ReadTemplate.kind "bsrq $1,${0:q}" = some [.scan] := by decide +kernel
example : ReadTemplate.kind "pause" = some [.relax] := by decide +kernel
example : ReadTemplate.kind "cmpl $1, $0" = some [.cmp] := by decide +kernel
example : ReadTemplate.kind "cmove $1, $0" = some [.cmov] := by decide +kernel
example : ReadTemplate.kind "cmpq $2, $1; cmove $3, $0" = some [.cmp, .cmov] := by decide +kernel
example : ReadTemplate.kind "cmp $2, $1; cmovne $3, $0; pause" = some [.cmp, .cmov, .relax] := by decide +kernel
example : ReadTemplate.kind "movq %gs:$1, $0; tzcnt $2, $1" = some [.load, .scan] := by decide +kernel

/- Stores, read-modify-writes, extra instructions and immediates are rejected. -/
example : ReadTemplate.kind "movq $1, %gs:$0" = none := by decide +kernel
example : ReadTemplate.kind "movq $1, $0" = none := by decide +kernel
example : ReadTemplate.kind "movq %gs:$1, $$0" = none := by decide +kernel
example : ReadTemplate.kind "incq %gs:$0" = none := by decide +kernel
example : ReadTemplate.kind "lock xaddl $0, $1" = none := by decide +kernel
example : ReadTemplate.kind "movq %gs:$1, $0; movq $0, $1" = none := by decide +kernel
example : ReadTemplate.kind "movq %gs:$1, $0\\0Amfence" = none := by decide +kernel
example : ReadTemplate.kind "pushf" = none := by decide +kernel
example : ReadTemplate.kind "cmp $$1, $0" = none := by decide +kernel
example : ReadTemplate.kind "cmp $1, %gs:$0" = none := by decide +kernel
example : ReadTemplate.kind "cmove $$1, $0" = none := by decide +kernel
example : ReadTemplate.kind "cmovfoo $1, $0" = none := by decide +kernel
example : ReadTemplate.kind "cmpl $1, $0; movq $0, $1" = none := by decide +kernel
example : ReadTemplate.kind "cmpl $1, $0;; cmove $1, $0" = none := by decide +kernel
example : ReadTemplate.kind "; cmpl $1, $0" = none := by decide +kernel
example : ReadTemplate.kind "cmpl $1, $0;" = none := by decide +kernel
example : ReadTemplate.kind "" = none := by decide +kernel

/- The checker without templates still rejects the same function. -/
example : ReadOnly.checkReturning (calls "movq %gs:$1, $0") = false := by decide +kernel
example : ReadOnly.checkTemplates (calls "lock incl $0") = false := by decide +kernel

/- A flag-only test may read a memory operand. The modifying variants cannot. -/
example : ReadOnly.VerifiedTemplates (calls " btq  $2,$1") :=
  ReadOnly.verifiedTemplates (by decide +kernel)
example : ReadOnly.VerifiedTemplates (calls "cmp $2,$1\\0A\\09cmove $3,$0") :=
  ReadOnly.verifiedTemplates (by decide +kernel)
example : ReadTemplate.kind "testq %rax,%rax; sete %al" = some [.test, .setcc] := by decide +kernel
example : ReadTemplate.kind "lea 0(%rip), $0" = some [.lea] := by decide +kernel
example : ReadTemplate.kind "movzbl $1,$0; movslq %eax,%rcx" = some [.extend, .extend] := by decide +kernel
example : ReadTemplate.kind "xorq %rax,%rax; sbbq %rcx,%rdx; negq %rdx" =
    some [.alu, .alu, .unary] := by decide +kernel
example : ReadTemplate.kind "endbr64; nop; cdq; cqo; ud2" =
    some [.landing, .nop, .convert, .convert, .trap] := by decide +kernel

example : ReadTemplate.kind "movq %rax,(%rdi)" = none := by decide +kernel
example : ReadTemplate.kind "pushq %rax" = none := by decide +kernel
example : ReadTemplate.kind "stosq" = none := by decide +kernel
example : ReadTemplate.kind "xchgq %rax,(%rdi)" = none := by decide +kernel
example : ReadTemplate.kind "lock addq %rax,(%rdi)" = none := by decide +kernel
example : ReadTemplate.kind "btsq $2,$1" = none := by decide +kernel
example : ReadTemplate.kind "addq $1,$0" = none := by decide +kernel
example : ReadTemplate.kind "notq $0" = none := by decide +kernel
example : ReadTemplate.kind "setne $0" = none := by decide +kernel
example : ReadTemplate.kind "pause\\0A\\09movq %rax,(%rdi)" = none := by decide +kernel

/- Check the actual decoder as well as the text filter. -/
open Solver.EndToEnd.LinkedReadTemplate in
example : ([[0x48, 0x89, 0x07], [0x50], [0x48, 0xab], [0x48, 0x87, 0x07],
            [0xf0, 0x48, 0x01, 0x07], [0x48, 0x0f, 0xab, 0x07]] : List (List UInt8)).all
    (fun bs => (Solver.Binary.decodeAs classify Allocation.op bs).isNone) = true := by decide +kernel

/- Only the one-byte destination with the declared address and mask decodes. -/
private def mask : LinkedMask.Binding :=
  ⟨[], ⟨[], 0, 0, 0, 0⟩, ⟨0, [0xf0, 0x80, 0x4f, 8, 2]⟩, .rdi, none, .s1, 8, true, 2⟩

example : Solver.Binary.decode mask.code.bytes = some (.user mask.op) := by decide +kernel

example : ([[0x80, 0x4f, 8, 2], [0xf0, 0x83, 0x4f, 8, 2], [0xf0, 0x80, 0x4e, 8, 2],
            [0xf0, 0x80, 0x4f, 9, 2], [0xf0, 0x80, 0xcf, 2], [0xf0, 0x80, 0x4f, 8, 3],
            [0xf0, 0x80, 0x4f, 8, 2, 0x88, 0x07]] : List (List UInt8)).all
    (fun bs => decide (Solver.Binary.decode bs ≠ some (.user { mask.op with len := bs.length }))) =
    true := by decide +kernel

private def emptySite : EnvSpec.Asm.Site :=
  ⟨"entry", 0, none, false, [], "x86_64-unknown-linux-gnu", .emptyMemoryClobber,
    "", ["sideeffect"], "~{memory}", ["memory"], "void", []⟩

example : emptySite.isBarrier = true := by decide +kernel
example : [{ emptySite with text := "nop" }, { emptySite with text := "movq %rax,(%rdi)" },
           { emptySite with operands := ["ptr %p"] }, { emptySite with result := some "%r" },
           { emptySite with callbr := true }].all (fun s => !s.isBarrier) = true := by decide +kernel
