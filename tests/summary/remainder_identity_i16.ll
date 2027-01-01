target datalayout = "e-p:64:64"

; A dividend in [-8, -1] has magnitude at most 8, strictly below every
; divisor magnitude in [9, 16], so srem returns the dividend unchanged.
define internal i16 @below_magnitude(i16 %x, i1 %k) {
entry:
  %low = and i16 %x, 7
  %num = add i16 %low, -8
  %den = select i1 %k, i16 -16, i16 -9
  %r = srem i16 %num, %den
  ret i16 %r
}

define i1 @use_below_magnitude(i16 %x, i16 %y, i1 %k) {
entry:
  %r = call i16 @below_magnitude(i16 %x, i1 %k)
  %q = udiv i16 %y, %r
  %ok = icmp ne i16 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
