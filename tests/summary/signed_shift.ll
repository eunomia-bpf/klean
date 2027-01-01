; [-16,-1] scaled by [2,8] includes the minimum signed byte.
define i8 @negative_left(i8 %x, i8 %y) {
entry:
  %base = or i8 %x, -16
  %bits = and i8 %y, 2
  %count = add nuw i8 %bits, 1
  %p = shl nsw i8 %base, %count
  ret i8 %p
}

define i8 @use_negative_left(i8 %x, i8 %y) {
entry:
  %p = call i8 @negative_left(i8 %x, i8 %y)
  %q = udiv i8 %x, %p
  %ok = icmp ne i8 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %q
no:
  ret i8 0
}

; The factor 2^7 must remain positive even though it sets the sign bit.
define i8 @top_left(i8 %y) {
entry:
  %count = and i8 %y, 7
  %p = shl nsw i8 -1, %count
  ret i8 %p
}

define i8 @use_top_left(i8 %y) {
entry:
  %p = call i8 @top_left(i8 %y)
  %r = urem i8 %y, %p
  %ok = icmp ne i8 %r, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %r
no:
  ret i8 0
}
