; A product of two nonzero bounded inputs can safely divide a caller's word.
define i8 @scaled_factor(i8 %x, i8 %y) {
entry:
  %a = and i8 %x, 3
  %b = and i8 %y, 7
  %p = add nuw i8 %a, 1
  %q = add nuw i8 %b, 1
  %factor = mul nuw nsw i8 %p, %q
  ret i8 %factor
}

define i8 @divide_scaled(i8 %x, i8 %y) {
entry:
  %factor = call i8 @scaled_factor(i8 %x, i8 %y)
  %value = udiv i8 %x, %factor
  %ok = icmp ult i8 %value, 9
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %value
no:
  ret i8 0
}

; Variable counts exercise both the lower and upper endpoints.
define i8 @scaled_left(i8 %x, i8 %y) {
entry:
  %small = and i8 %x, 1
  %base = add nuw i8 %small, 1
  %count = and i8 %y, 1
  %result = shl nuw nsw i8 %base, %count
  ret i8 %result
}

define i8 @scaled_right(i8 %x, i8 %y) {
entry:
  %offset = and i8 %x, 7
  %base = add nuw i8 %offset, 8
  %bit = and i8 %y, 1
  %count = add nuw i8 %bit, 1
  %result = lshr i8 %base, %count
  ret i8 %result
}

define i8 @use_left(i8 %x, i8 %y) {
entry:
  %k = call i8 @scaled_left(i8 %x, i8 %y)
  %v = shl i8 %x, %k
  %r = urem i8 %v, %k
  %ok = icmp eq i8 %r, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %v
no:
  ret i8 0
}

define i8 @use_right(i8 %x, i8 %y) {
entry:
  %k = call i8 @scaled_right(i8 %x, i8 %y)
  %v = lshr i8 %x, %k
  %r = urem i8 %v, %k
  %ok = icmp eq i8 %r, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %v
no:
  ret i8 0
}
