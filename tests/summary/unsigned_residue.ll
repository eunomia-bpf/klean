target datalayout = "e-p:64:64"

; Dividend in [1, 15] is strictly below every divisor in [16, 31], so the
; unsigned remainder is the dividend itself: both endpoints survive, and
; the result is nonzero, remaining safe as a caller division divisor and
; usable as a caller shift count.
define internal i16 @residue(i16 %x, i16 %y) {
entry:
  %xmask = and i16 %x, 14
  %dividend = add nuw nsw i16 %xmask, 1
  %ymask = and i16 %y, 15
  %divisor = add nuw nsw i16 %ymask, 16
  %r = urem i16 %dividend, %divisor
  ret i16 %r
}

define i1 @use_residue(i16 %x, i16 %y) {
entry:
  %r = call i16 @residue(i16 %x, i16 %y)
  %v = shl i16 %x, %r
  %w = udiv i16 %x, %r
  %shift_ok = icmp ne i16 %v, 0
  %div_ok = icmp ne i16 %w, 0
  %ok = and i1 %shift_ok, %div_ok
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
