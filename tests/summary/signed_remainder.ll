; The sign of a negative divisor does not change the nonnegative result.
define i8 @positive_residue(i8 %x, i1 %k) {
entry:
  %num = and i8 %x, 127
  %den = select i1 %k, i8 -8, i8 -3
  %r = srem i8 %num, %den
  ret i8 %r
}

define i1 @use_positive_residue(i8 %x, i1 %k) {
entry:
  %r = call i8 @positive_residue(i8 %x, i1 %k)
  %v = shl i8 1, %r
  %c = icmp eq i8 %v, 1
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; A dividend in [-4,-1] stays unchanged for every divisor in [5,8].
define i8 @negative_residue(i8 %x, i1 %k) {
entry:
  %low = and i8 %x, 3
  %num = add i8 %low, -4
  %den = select i1 %k, i8 5, i8 8
  %r = srem i8 %num, %den
  ret i8 %r
}

define i1 @use_negative_residue(i8 %x, i1 %k) {
entry:
  %r = call i8 @negative_residue(i8 %x, i1 %k)
  %v = udiv i8 %x, %r
  %c = icmp eq i8 %v, 0
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
