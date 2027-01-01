target datalayout = "e-p:64:64"

declare i8 @llvm.cttz.i8(i8, i1 immarg)

; The maximum count on [13,20] occurs at 16. Carry the argument across a cut.
define internal i8 @alignment_count(i8 %input) {
entry:
  %low = and i8 %input, 7
  %offset = add i8 %low, 13
  br label %count
count:
  %zeros = call i8 @llvm.cttz.i8(i8 %offset, i1 true)
  ret i8 %zeros
}

define i1 @shift_by_alignment(i8 %input, i8 %x) {
entry:
  %zeros = call i8 @alignment_count(i8 %input)
  %amount = add i8 %zeros, 3
  %shifted = shl i8 %x, %amount
  %ok = icmp ne i8 %shifted, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

define internal i8 @defined_trailing_zero(i8 %input) {
entry:
  %zeros = call i8 @llvm.cttz.i8(i8 %input, i1 false)
  ret i8 %zeros
}
