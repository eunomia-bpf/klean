; Both operands are negative. Truncation toward zero gives [2,5].
define i8 @same_sign(i8 %x, i1 %k) {
entry:
  %low = and i8 %x, 3
  %num = add i8 %low, -11
  %den = select i1 %k, i8 -3, i8 -2
  %q = sdiv i8 %num, %den
  ret i8 %q
}

define i1 @use_same_sign(i8 %x, i1 %k) {
entry:
  %q = call i8 @same_sign(i8 %x, i1 %k)
  %n = sub nuw i8 %q, 1
  %v = shl i8 1, %n
  %r = udiv i8 %v, %n
  %c = icmp eq i8 %r, 0
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; [-15,-12] / [2,3] gives [-7,-4], encoded as [249,252].
define i8 @opposite_sign(i8 %x, i1 %k) {
entry:
  %low = and i8 %x, 3
  %num = add i8 %low, -15
  %den = select i1 %k, i8 2, i8 3
  %q = sdiv i8 %num, %den
  ret i8 %q
}

define i1 @use_opposite_sign(i8 %x, i1 %k) {
entry:
  %q = call i8 @opposite_sign(i8 %x, i1 %k)
  %n = sub nuw i8 %q, 248
  %v = shl i8 1, %n
  %r = udiv i8 %v, %n
  %c = icmp eq i8 %r, 0
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
