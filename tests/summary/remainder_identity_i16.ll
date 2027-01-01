; Dividend in [-8,-1] is strictly smaller in magnitude than every
; divisor in [-16,-9], so srem is the identity on the dividend: the
; full negative interval survives and remains nonzero as a caller
; division divisor.
define internal i16 @negative_identity(i16 %x, i16 %y) {
entry:
  %xmask = and i16 %x, 7
  %dividend = add i16 %xmask, -8
  %ymask = and i16 %y, 7
  %divisor = add i16 %ymask, -16
  %r = srem i16 %dividend, %divisor
  ret i16 %r
}

define i1 @divide_by_identity(i16 %x, i16 %y) {
entry:
  %r = call i16 @negative_identity(i16 %x, i16 %y)
  %v = udiv i16 %x, %r
  %ok = icmp ne i16 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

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
