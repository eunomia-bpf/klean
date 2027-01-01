; Logical shifts by zero preserve the non-singleton operand span.
define i8 @logical_by_zero(i8 %x, i8 %k) {
entry:
  %low = and i8 %x, 7
  %value = or i8 %low, 16
  %count = and i8 %k, 0
  %result = lshr i8 %value, %count
  ret i8 %result
}

define i1 @use_logical_by_zero(i8 %x, i8 %k) {
entry:
  %n = call i8 @logical_by_zero(i8 %x, i8 %k)
  %c = icmp ugt i8 %n, 15
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; The same shift with the count raised to the operand width (8) has no
; bounded result: a width-wide shift is not a legal bounded shift.
define i8 @logical_by_width(i8 %x, i8 %k) {
entry:
  %low = and i8 %x, 7
  %value = or i8 %low, 16
  %masked = and i8 %k, 0
  %count = add i8 %masked, 8
  %result = lshr i8 %value, %count
  ret i8 %result
}

define i1 @use_logical_by_width(i8 %x, i8 %k) {
entry:
  %n = call i8 @logical_by_width(i8 %x, i8 %k)
  %c = icmp ugt i8 %n, 15
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
