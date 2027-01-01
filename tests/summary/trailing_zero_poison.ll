target datalayout = "e-p:64:64"

declare i16 @llvm.cttz.i16(i16, i1 immarg)

; Masking by 3 keeps the input range [0, 3], which contains zero. With the
; zero-poison flag enabled, zero has no defined trailing-zero count.
define internal i16 @poisoned_trailing(i16 %input) {
entry:
  %x = and i16 %input, 3
  %zeros = call i16 @llvm.cttz.i16(i16 %x, i1 true)
  ret i16 %zeros
}

; The same masked range with the flag disabled is defined: zero counts as
; the full width, 16, and the other inputs give 0 or 1.
define internal i16 @defined_trailing(i16 %input) {
entry:
  %x = and i16 %input, 3
  %zeros = call i16 @llvm.cttz.i16(i16 %x, i1 false)
  ret i16 %zeros
}
