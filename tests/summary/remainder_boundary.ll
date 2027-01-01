target datalayout = "e-p:64:64"

; Dividend in [1, 4] is strictly below every divisor in [5, 7], so the
; unsigned remainder is the dividend itself, keeping its positive lower
; bound and remaining safe as a caller division divisor.
define internal i8 @below_divisor(i8 %x, i8 %y) {
entry:
  %xmask = and i8 %x, 3
  %dividend = add nuw nsw i8 %xmask, 1
  %ymask = and i8 %y, 2
  %divisor = add nuw nsw i8 %ymask, 5
  %r = urem i8 %dividend, %divisor
  ret i8 %r
}

define i1 @divide_by_below(i8 %x, i8 %y) {
entry:
  %r = call i8 @below_divisor(i8 %x, i8 %y)
  %v = udiv i8 %x, %r
  %ok = icmp ne i8 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Dividend and divisor both span [5, 8]: at equality the remainder can be
; zero, so no positive lower bound survives.
define internal i8 @at_equality(i8 %x, i8 %y) {
entry:
  %xmask = and i8 %x, 3
  %dividend = add nuw nsw i8 %xmask, 5
  %ymask = and i8 %y, 3
  %divisor = add nuw nsw i8 %ymask, 5
  %r = urem i8 %dividend, %divisor
  ret i8 %r
}

define i1 @shift_by_equality(i8 %x, i8 %y) {
entry:
  %r = call i8 @at_equality(i8 %x, i8 %y)
  %v = shl i8 %x, %r
  %ok = icmp ne i8 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; A caller dividing by an equality remainder must get no credit: the
; remainder may be zero.
define i1 @divide_by_equality(i8 %x, i8 %y) {
entry:
  %r = call i8 @at_equality(i8 %x, i8 %y)
  %v = udiv i8 %x, %r
  %ok = icmp ne i8 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
