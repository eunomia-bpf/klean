target datalayout = "e-p:64:64"

; Both operands vary. The difference spans [1,7].
define internal i8 @distance(i8 %x, i8 %y) {
entry:
  %low = and i8 %x, 3
  %high = add nuw nsw i8 %low, 4
  %offset = and i8 %y, 3
  %d = sub nuw nsw i8 %high, %offset
  ret i8 %d
}

define i1 @shift_distance(i8 %x, i8 %y) {
entry:
  %n = call i8 @distance(i8 %x, i8 %y)
  %v = shl i8 %x, %n
  %ok = icmp ne i8 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Every difference borrows, but the signed subtraction is in range.
define internal i8 @negative_distance(i8 %x, i8 %y) {
entry:
  %low = and i8 %x, 3
  %high = add nuw nsw i8 %low, 4
  %offset = and i8 %y, 3
  %d = sub nsw i8 %offset, %high
  ret i8 %d
}

define i1 @divide_by_distance(i8 %x, i8 %y) {
entry:
  %n = call i8 @negative_distance(i8 %x, i8 %y)
  %v = udiv i8 %x, %n
  %ok = icmp ne i8 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; A zero result and a borrow are both possible.
define internal i8 @mixed_distance(i8 %x) {
entry:
  %low = and i8 %x, 3
  %d = sub nsw i8 %low, 1
  ret i8 %d
}

define i1 @test_distance(i8 %x) {
entry:
  %d = call i8 @mixed_distance(i8 %x)
  %ok = icmp ne i8 %d, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
