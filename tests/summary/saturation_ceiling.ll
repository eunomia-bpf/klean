target datalayout = "e-p:64:64"

declare i16 @llvm.uadd.sat.i16(i16, i16)

; Both operands have lower bounds above 32767, so every pair sums past
; the i16 ceiling 65535 and saturates.
define internal i16 @ceiling_sum(i16 %x, i16 %y) {
entry:
  %a = or i16 %x, -32768
  %b = or i16 %y, -16384
  %sum = call i16 @llvm.uadd.sat.i16(i16 %a, i16 %b)
  ret i16 %sum
}

; The saturated result is a nonzero singleton divisor.
define i1 @use_ceiling_sum(i16 %x, i16 %n, i16 %y) {
entry:
  %k = call i16 @ceiling_sum(i16 %n, i16 %y)
  %q = udiv i16 %x, %k
  %ok = icmp ne i16 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; A single ceiling operand fixes the sum regardless of the other input.
define internal i16 @fixed_ceiling(i16 %x, i16 %y) {
entry:
  %top = or i16 %x, -1
  %sum = call i16 @llvm.uadd.sat.i16(i16 %top, i16 %y)
  ret i16 %sum
}

define i1 @use_fixed_ceiling(i16 %x, i16 %n, i16 %y) {
entry:
  %k = call i16 @fixed_ceiling(i16 %n, i16 %y)
  %q = udiv i16 %x, %k
  %ok = icmp ne i16 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
