; [21,22] divided by [8,9] always has quotient 2 and remainder [3,6].
define i8 @bounded_urem(i8 %x, i8 %y) {
entry:
  %a = and i8 %x, 1
  %b = and i8 %y, 1
  %n = add nuw i8 %a, 21
  %d = add nuw i8 %b, 8
  %r = urem i8 %n, %d
  ret i8 %r
}

define i8 @use_bounded_urem(i8 %x, i8 %y) {
entry:
  %r = call i8 @bounded_urem(i8 %x, i8 %y)
  %q = udiv i8 %x, %r
  %v = lshr i8 %q, %r
  %ok = icmp ne i8 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %v
no:
  ret i8 0
}

; [-22,-21] divided by [-9,-8] has remainder [-6,-3], encoded as [250,253].
define i8 @bounded_srem(i8 %x, i8 %y) {
entry:
  %a = and i8 %x, 1
  %b = and i8 %y, 1
  %n = sub nsw i8 -21, %a
  %d = sub nsw i8 -8, %b
  %r = srem i8 %n, %d
  ret i8 %r
}

define i8 @use_bounded_srem(i8 %x, i8 %y) {
entry:
  %r = call i8 @bounded_srem(i8 %x, i8 %y)
  %q = sdiv i8 %x, %r
  %ok = icmp ne i8 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i8 %q
no:
  ret i8 0
}
