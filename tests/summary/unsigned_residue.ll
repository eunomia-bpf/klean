target datalayout = "e-p:64:64"

; Dividend in [1, 15] stays below every divisor in [16, 31], so the
; remainder keeps both endpoints of the dividend.
define internal i16 @below_divisor(i16 %x, i16 %y) {
entry:
  %lmask = and i16 %x, 15
  %dividend = or i16 %lmask, 1
  %hmask = and i16 %y, 15
  %divisor = or i16 %hmask, 16
  %r = urem i16 %dividend, %divisor
  ret i16 %r
}

; The remainder feeds both a shift count and a nonzero divisor.
define i1 @use_residue(i16 %x, i16 %n, i16 %y) {
entry:
  %r = call i16 @below_divisor(i16 %n, i16 %y)
  %shifted = shl i16 %x, %r
  %q = udiv i16 %x, %r
  %ok = icmp eq i16 %shifted, %q
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
