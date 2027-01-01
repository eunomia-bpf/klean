target datalayout = "e-p:64:64"

declare i8 @llvm.sadd.sat.i8(i8, i8)
declare i8 @llvm.ssub.sat.i8(i8, i8)

define internal i8 @signed_count(i8 %n) {
entry:
  %low = and i8 %n, 127
  %high = call i8 @llvm.sadd.sat.i8(i8 %low, i8 121)
  br label %offset
offset:
  %count = call i8 @llvm.ssub.sat.i8(i8 %high, i8 120)
  ret i8 %count
}

define i1 @use_signed_count(i8 %x, i8 %n) {
entry:
  %k = call i8 @signed_count(i8 %n)
  %q = udiv i8 %x, %k
  %shift = shl i8 %q, %k
  %ok = icmp ne i8 %shift, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

define internal i8 @negative_difference(i8 %n) {
entry:
  %low = and i8 %n, 127
  %delta = call i8 @llvm.ssub.sat.i8(i8 -122, i8 %low)
  ret i8 %delta
}

define i1 @use_negative_difference(i8 %x, i8 %n) {
entry:
  %d = call i8 @negative_difference(i8 %n)
  %q = sdiv i8 %x, %d
  %ok = icmp ne i8 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
