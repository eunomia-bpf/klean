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
