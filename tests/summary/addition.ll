; Both endpoint sums carry. The signed sum stays between 1 and 7.
define i8 @wrapped_sum(i8 %x, i8 %y) {
entry:
  %negative = or i8 %x, -4
  %low = and i8 %y, 3
  %positive = add nuw i8 %low, 5
  %count = add nsw i8 %negative, %positive
  ret i8 %count
}

define i8 @use_wrapped_sum(i8 %x, i8 %y) {
entry:
  %count = call i8 @wrapped_sum(i8 %x, i8 %y)
  %shifted = lshr i8 %x, %count
  %value = udiv i8 %shifted, %count
  %ok = icmp eq i8 %value, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %value
no:
  ret i8 0
}

; The unsigned sum carries and the signed sum overflows. Only plain add
; is defined for the entire range. The wrapped result is in [1,4].
define i8 @plain_sum(i8 %x) {
entry:
  %low = and i8 %x, 3
  %negative = add nuw i8 %low, 129
  %result = add i8 -128, %negative
  ret i8 %result
}

define i8 @use_plain_sum(i8 %x) {
entry:
  %divisor = call i8 @plain_sum(i8 %x)
  %value = urem i8 %x, %divisor
  %ok = icmp eq i8 %value, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %value
no:
  ret i8 0
}
