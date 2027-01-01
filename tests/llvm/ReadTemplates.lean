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

theorem test_excludes : ReadOnly.VerifiedTemplates (calls " btq  $2,$1") :=
  ReadOnly.verifiedTemplates (by decide +kernel)

theorem trap_excludes : ReadOnly.VerifiedTemplates (calls " ud2 ") :=
  ReadOnly.verifiedTemplates (by decide +kernel)

example : ReadTemplate.kind " btq  $2,$1" = some .test := by decide +kernel
example : ReadTemplate.kind " ud2 " = some .trap := by decide +kernel
example : ReadTemplate.kind "movl %gs:$1, $0" = some .load := by decide +kernel
example : ReadTemplate.kind "bsrq $1,${0:q}" = some .scan := by decide +kernel
example : ReadTemplate.kind "pause" = some .relax := by decide +kernel

/- Stores, read-modify-writes, extra instructions and immediates are rejected. -/
example : ReadTemplate.kind "movq $1, %gs:$0" = none := by decide +kernel
example : ReadTemplate.kind "movq $1, $0" = none := by decide +kernel
example : ReadTemplate.kind "movq %gs:$1, $$0" = none := by decide +kernel
example : ReadTemplate.kind "incq %gs:$0" = none := by decide +kernel
example : ReadTemplate.kind "lock xaddl $0, $1" = none := by decide +kernel
example : ReadTemplate.kind "movq %gs:$1, $0; movq $0, $1" = none := by decide +kernel
example : ReadTemplate.kind "movq %gs:$1, $0\\0Amfence" = none := by decide +kernel
example : ReadTemplate.kind "pushf" = none := by decide +kernel
example : ReadTemplate.kind " btsq  $1,$0" = none := by decide +kernel
example : ReadTemplate.kind "lock  btrq  $1,$0" = none := by decide +kernel
example : ReadTemplate.kind "ud2; incq $0" = none := by decide +kernel

/- The checker without templates still rejects the same function. -/
example : ReadOnly.checkReturning (calls "movq %gs:$1, $0") = false := by decide +kernel
example : ReadOnly.checkTemplates (calls "lock incl $0") = false := by decide +kernel
