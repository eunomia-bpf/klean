; Products [520,642] lose two multiples of 256 and stay nonzero.
define i8 @modular_product(i8 %x, i8 %y) {
entry:
  %low = and i8 %x, 3
  %base = add nuw i8 %low, 104
  %bit = and i8 %y, 1
  %factor = add nuw i8 %bit, 5
  %p = mul i8 %base, %factor
  ret i8 %p
}

define i8 @use_modular_product(i8 %x, i8 %y) {
entry:
  %p = call i8 @modular_product(i8 %x, i8 %y)
  %q = udiv i8 %x, %p
  %ok = icmp ne i8 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %q
no:
  ret i8 0
}

; Scaling [104,107] by eight loses three multiples of 256.
define i8 @modular_shift(i8 %x) {
entry:
  %low = and i8 %x, 3
  %base = add nuw i8 %low, 104
  %p = shl i8 %base, 3
  ret i8 %p
}

define i8 @use_modular_shift(i8 %x) {
entry:
  %p = call i8 @modular_shift(i8 %x)
  %r = urem i8 %x, %p
  %ok = icmp ne i8 %r, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %r
no:
  ret i8 0
}
