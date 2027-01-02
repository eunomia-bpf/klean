; The quotient is [1,4] for every input.
define i8 @exact_unit(i8 %x) {
entry:
  %low = and i8 %x, 3
  %num = add nuw i8 %low, 1
  %q = udiv exact i8 %num, 1
  ret i8 %q
}

define i1 @use_exact_unit(i8 %x) {
entry:
  %q = call i8 @exact_unit(i8 %x)
  %s = shl i8 1, %q
  %v = udiv i8 %s, %q
  %c = icmp eq i8 %v, 0
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Negation is defined throughout [1,4]. Encoded quotient is [252,255].
define i8 @exact_negative(i8 %x) {
entry:
  %low = and i8 %x, 3
  %num = add nuw i8 %low, 1
  %q = sdiv exact i8 %num, -1
  ret i8 %q
}

define i1 @use_exact_negative(i8 %x) {
entry:
  %q = call i8 @exact_negative(i8 %x)
  %n = sub nuw i8 %q, 251
  %v = shl i8 1, %n
  %c = icmp eq i8 %v, 0
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; The divisor varies over [2,5]. A zero dividend is always divisible.
define i8 @exact_zero(i8 %x) {
entry:
  %low = and i8 %x, 3
  %den = add nuw i8 %low, 2
  %q = udiv exact i8 0, %den
  ret i8 %q
}

define i8 @exact_constant() {
entry:
  %q = sdiv exact i8 -21, -3
  ret i8 %q
}

define i1 @use_exact_pair(i8 %x) {
entry:
  %zero = call i8 @exact_zero(i8 %x)
  %seven = call i8 @exact_constant()
  %n = add nuw i8 %zero, %seven
  %v = shl i8 1, %n
  %r = udiv i8 %v, %n
  %c = icmp eq i8 %r, 0
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
