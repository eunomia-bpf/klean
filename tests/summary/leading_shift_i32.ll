target datalayout = "e-p:64:64"

declare i32 @llvm.ctlz.i32(i32, i1 immarg)

; Bit 24 stays set above a free low byte, so the width minus the
; highest set bit is exactly seven for every input.
define internal i32 @leading_shift_count(i32 %x) {
entry:
  %low = and i32 %x, 255
  %tag = or i32 %low, 16777216
  %count = call i32 @llvm.ctlz.i32(i32 %tag, i1 true)
  ret i32 %count
}

define i1 @use_leading_shift(i32 %n) {
entry:
  %count = call i32 @leading_shift_count(i32 %n)
  %amount = trunc i32 %count to i8
  %bit = shl i8 1, %amount
  %ok = icmp ne i8 %bit, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
