target datalayout = "e-p:64:64"

declare i8 @llvm.ctlz.i8(i8, i1 immarg)
declare i16 @llvm.ctlz.i16(i16, i1 immarg)

define internal i8 @leading_count(i8 %x) {
entry:
  %low = and i8 %x, 126
  %positive = or i8 %low, 1
  br label %measure
measure:
  %count = call i8 @llvm.ctlz.i8(i8 %positive, i1 true)
  ret i8 %count
}

define i1 @use_leading_count(i8 %x, i8 %n) {
entry:
  %k = call i8 @leading_count(i8 %n)
  %q = udiv i8 %x, %k
  %shift = shl i8 %q, %k
  %ok = icmp ne i8 %shift, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

define internal i8 @defined_zero(i8 %x) {
entry:
  %small = and i8 %x, 15
  %count = call i8 @llvm.ctlz.i8(i8 %small, i1 false)
  ret i8 %count
}

define internal i16 @leading_count_i16(i1 %at256) {
entry:
  %value = select i1 %at256, i16 256, i16 255
  %count = call i16 @llvm.ctlz.i16(i16 %value, i1 true)
  ret i16 %count
}
