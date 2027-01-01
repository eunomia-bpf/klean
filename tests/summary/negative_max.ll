target datalayout = "e-p:64:64"

declare i8 @llvm.smax.i8(i8, i8)
declare i8 @llvm.umax.i8(i8, i8)

; 240 - (0..15) spans raw 240..225, i.e. signed -16..-31: wholly
; negative. smax with -24 clamps that interval to signed -24..-16,
; whose exact unsigned encoding is 232..240.
define internal i8 @negative_max(i8 %x) {
entry:
  %mask = and i8 %x, 15
  %neg = sub i8 240, %mask
  %r = call i8 @llvm.smax.i8(i8 %neg, i8 -24)
  ret i8 %r
}

define i1 @use_negative_max(i8 %x, i8 %n) {
entry:
  %k = call i8 @negative_max(i8 %n)
  %q = udiv i8 %x, %k
  %ok = icmp ne i8 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
