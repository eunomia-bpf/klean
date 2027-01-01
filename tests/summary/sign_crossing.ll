target datalayout = "e-p:64:64"

declare i8 @llvm.umin.i8(i8, i8)
declare i8 @llvm.umax.i8(i8, i8)

; Source interval [126, 129] straddles the i8 sign bit: 126 and 127 are
; non-negative, 128 and 129 are negative. Sign-extending to i16 therefore
; reaches both the low word (126, 127) and the high word (65408..65409).
define internal i16 @cross_sign(i8 %x) {
entry:
  %capped = call i8 @llvm.umin.i8(i8 %x, i8 129)
  %v = call i8 @llvm.umax.i8(i8 %capped, i8 126)
  %w = sext i8 %v to i16
  ret i16 %w
}

define i1 @test_cross_sign(i8 %x) {
entry:
  %n = call i16 @cross_sign(i8 %x)
  %ok = icmp eq i16 %n, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
