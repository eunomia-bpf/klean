; Every count in [2,3] discards only zero bits.
define i8 @logical(i8 %k) {
entry:
  %bit = and i8 %k, 1
  %count = add i8 %bit, 2
  %result = lshr exact i8 16, %count
  ret i8 %result
}

; Negative operands use sign extension. The encoded range is [248,252].
define i8 @arithmetic(i8 %k) {
entry:
  %bit = and i8 %k, 1
  %count = add i8 %bit, 1
  %result = ashr exact i8 -16, %count
  ret i8 %result
}

; Both returned intervals must give a valid count and a nonzero divisor.
define i1 @use_shifts(i8 %x, i8 %y) {
entry:
  %l = call i8 @logical(i8 %x)
  %a = call i8 @arithmetic(i8 %y)
  %k = sub nuw i8 %a, 247
  %left = shl i8 1, %l
  %right = shl i8 1, %k
  %p = udiv i8 %left, %k
  %q = udiv i8 %right, %l
  %c = icmp eq i8 %p, %q
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
