target datalayout = "e-p:64:64"

declare i8 @llvm.uadd.sat.i8(i8, i8)
declare i8 @llvm.usub.sat.i8(i8, i8)

; Saturate at the top of the byte, then translate [249, 255] to [1, 7].
define internal i8 @sat_count(i8 %n) {
entry:
  %high = call i8 @llvm.uadd.sat.i8(i8 %n, i8 249)
  br label %offset
offset:
  %count = call i8 @llvm.usub.sat.i8(i8 %high, i8 248)
  ret i8 %count
}

define i1 @use_sat_count(i8 %x, i8 %n) {
entry:
  %k = call i8 @sat_count(i8 %n)
  %q = udiv i8 %x, %k
  %shift = shl i8 %q, %k
  %ok = icmp ne i8 %shift, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Underflow is zero. The largest difference occurs at the smallest subtrahend.
define internal i8 @sat_difference(i8 %n) {
entry:
  %delta = call i8 @llvm.usub.sat.i8(i8 6, i8 %n)
  ret i8 %delta
}
