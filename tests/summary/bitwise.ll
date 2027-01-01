; Both variable operands always have bit 3 set.
define i8 @and_divisor(i8 %x, i8 %y) {
entry:
  %l = and i8 %x, 3
  %r = and i8 %y, 1
  %a = add i8 %l, 12
  %b = add i8 %r, 10
  %d = and i8 %a, %b
  ret i8 %d
}

define i1 @divide_by_and(i8 %x, i8 %y) {
entry:
  %d = call i8 @and_divisor(i8 %x, i8 %y)
  %q = udiv i8 %x, %d
  %c = icmp eq i8 %q, 0
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Overlap is possible. The result still fits a shift and excludes zero.
define i8 @or_count(i8 %x) {
entry:
  %l = and i8 %x, 7
  %d = or i8 %l, 2
  ret i8 %d
}

define i1 @shift_by_or(i8 %x) {
entry:
  %d = call i8 @or_count(i8 %x)
  %v = shl i8 %x, %d
  %r = urem i8 %x, %d
  %c = icmp eq i8 %v, %r
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Bit 3 cancels, bit 2 survives and the two low bits may vary.
define i8 @xor_count(i8 %x, i8 %y) {
entry:
  %l = and i8 %x, 3
  %r = and i8 %y, 1
  %a = add i8 %l, 12
  %b = add i8 %r, 10
  %d = xor i8 %a, %b
  ret i8 %d
}

define i1 @shift_by_xor(i8 %x, i8 %y) {
entry:
  %d = call i8 @xor_count(i8 %x, i8 %y)
  %v = lshr i8 %x, %d
  %r = urem i8 %x, %d
  %c = icmp eq i8 %v, %r
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
