; The divisor varies over the non-singleton positive interval [2,9].
; A zero dividend is exactly divisible by every divisor in it, so the
; quotient is always 0.
define i16 @exact_zero_i16(i16 %x) {
entry:
  %low = and i16 %x, 7
  %den = add nuw i16 %low, 2
  %q = udiv exact i16 0, %den
  ret i16 %q
}

define i1 @use_exact_zero_i16(i16 %x) {
entry:
  %q = call i16 @exact_zero_i16(i16 %x)
  %n = add nuw i16 %q, 15
  %v = shl i16 1, %n
  %r = udiv i16 %v, %v
  %c = icmp eq i16 %r, 1
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
