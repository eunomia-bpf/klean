target datalayout = "e-p:64:64"

declare i16 @llvm.uadd.sat.i16(i16, i16)

; 65535 + %n saturates at the i16 ceiling for every value of %n.
define internal i16 @sat_ceiling(i16 %n) {
entry:
  %k = call i16 @llvm.uadd.sat.i16(i16 %n, i16 65535)
  ret i16 %k
}

define i1 @use_sat_ceiling(i16 %x, i16 %n) {
entry:
  %k = call i16 @sat_ceiling(i16 %n)
  %q = udiv i16 %x, %k
  %wrap = add i16 %k, 1
  %ok = icmp eq i16 %wrap, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
