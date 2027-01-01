; Negative factors in [-4,-1] and [-8,-1] produce a shift count in [1,32].
define i8 @positive_product(i8 %x, i8 %y) {
entry:
  %a = or i8 %x, -4
  %b = or i8 %y, -8
  %p = mul nsw i8 %a, %b
  ret i8 %p
}

define i64 @use_positive_product(i8 %x, i8 %y, i64 %word) {
entry:
  %p = call i8 @positive_product(i8 %x, i8 %y)
  %k = zext i8 %p to i64
  %v = lshr i64 %word, %k
  %ok = icmp ne i64 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i64 %v
no:
  ret i64 0
}

; The lower endpoint is exactly the most negative signed byte.
define i8 @negative_product(i8 %x, i8 %y) {
entry:
  %a = or i8 %x, -16
  %t = and i8 %y, 7
  %b = add nuw i8 %t, 1
  %p = mul nsw i8 %a, %b
  ret i8 %p
}

define i8 @use_negative_product(i8 %x, i8 %y) {
entry:
  %p = call i8 @negative_product(i8 %x, i8 %y)
  %v = udiv i8 %x, %p
  %ok = icmp ne i8 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %v
no:
  ret i8 0
}
