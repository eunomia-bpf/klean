; Positive arithmetic shifts use the largest count for the smallest result.
define i8 @positive_shift(i8 %x, i8 %k) {
entry:
  %low = and i8 %x, 7
  %value = or i8 %low, 16
  %bit = and i8 %k, 1
  %count = add i8 %bit, 2
  %result = ashr i8 %value, %count
  ret i8 %result
}

define i1 @use_positive_shift(i8 %x, i8 %k) {
entry:
  %n = call i8 @positive_shift(i8 %x, i8 %k)
  %a = shl i8 1, %n
  %b = udiv i8 %a, %n
  %c = icmp eq i8 %b, 0
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; [-15,-12] shifted by 1 or 2 gives [-8,-3], encoded as [248,253].
define i8 @negative_shift(i8 %x, i8 %k) {
entry:
  %offset = and i8 %x, 3
  %neg = add i8 %offset, -15
  %bit = and i8 %k, 1
  %amount = add i8 %bit, 1
  %result = ashr i8 %neg, %amount
  ret i8 %result
}

define i1 @use_negative_shift(i8 %x, i8 %k) {
entry:
  %v = call i8 @negative_shift(i8 %x, i8 %k)
  %n = sub nuw i8 %v, 247
  %a = shl i8 1, %n
  %b = udiv i8 %a, %n
  %c = icmp eq i8 %b, 0
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; [124,131] straddles the sign bit. Both unsigned extrema use count 2.
define i8 @crossing_shift(i8 %x, i1 %k) {
entry:
  %low = and i8 %x, 7
  %mixed = add i8 %low, 124
  %count = select i1 %k, i8 1, i8 2
  %result = ashr i8 %mixed, %count
  ret i8 %result
}

define i1 @use_crossing_shift(i8 %x, i1 %k) {
entry:
  %v = call i8 @crossing_shift(i8 %x, i1 %k)
  %a = sub nuw i8 %v, 30
  %b = sub nuw i8 225, %v
  %q = udiv i8 %a, %b
  %c = icmp eq i8 %q, 0
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
