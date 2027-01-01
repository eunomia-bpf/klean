target datalayout = "e-p:64:64"

declare i16 @llvm.usub.sat.i16(i16, i16)

; The masked subtrahend is in [0, 7], so 9 minus it is in [2, 9]:
; saturation never engages and the result is strictly positive, safe
; as a caller division divisor.
define internal i16 @positive_difference(i16 %x) {
entry:
  %mask = and i16 %x, 7
  %diff = call i16 @llvm.usub.sat.i16(i16 9, i16 %mask)
  ret i16 %diff
}

define i1 @divide_by_positive(i16 %x) {
entry:
  %d = call i16 @positive_difference(i16 %x)
  %v = udiv i16 %x, %d
  %ok = icmp ne i16 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
