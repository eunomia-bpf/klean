target datalayout = "e-p:64:64"

; Source values stay below the i8 sign bit, so sign extension keeps [0, 3].
define internal i32 @positive_sign(i8 %x) {
entry:
  %v = and i8 %x, 3
  %w = sext i8 %v to i32
  ret i32 %w
}

define i1 @shift_by_positive(i8 %x) {
entry:
  %n = call i32 @positive_sign(i8 %x)
  %v = shl i32 %x, %n
  %ok = icmp ne i32 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; The subtraction can borrow, so the source can be negative (-1) and
; sign extension can produce 4294967295. Only the full word is sound.
define internal i32 @negative_sign(i8 %x) {
entry:
  %low = and i8 %x, 3
  %v = sub nsw i8 %low, 1
  %w = sext i8 %v to i32
  ret i32 %w
}

define i1 @test_negative(i8 %x) {
entry:
  %v = call i32 @negative_sign(i8 %x)
  %ok = icmp ne i32 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
