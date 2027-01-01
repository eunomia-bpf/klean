target datalayout = "e-p:64:64"

; Dividend [1, 15] stays strictly below every divisor in [16, 31], so the
; unsigned remainder is the dividend itself and keeps both endpoints.
define internal i16 @below_divisor(i16 %x, i16 %y) {
entry:
  %xmask = and i16 %x, 14
  %dividend = add nuw nsw i16 %xmask, 1
  %ymask = and i16 %y, 15
  %divisor = add nuw nsw i16 %ymask, 16
  %r = urem i16 %dividend, %divisor
  ret i16 %r
}

; The remainder is both a shift count below the word width and a nonzero
; divisor.
define i1 @use_remainder(i16 %x, i16 %n, i16 %m) {
entry:
  %r = call i16 @below_divisor(i16 %n, i16 %m)
  %q = udiv i16 %x, %r
  %scaled = shl i16 %q, %r
  %ok = icmp ne i16 %scaled, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
