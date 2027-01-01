target datalayout = "e-p:64:64"

; Masked below the i8 sign bit: every sext result stays in [0, 31].
define internal i32 @small_sign_extend(i8 %x) {
entry:
  %v = and i8 %x, 31
  %w = sext i8 %v to i32
  ret i32 %w
}

define i1 @shift_by_small_extend(i8 %x) {
entry:
  %n = call i32 @small_sign_extend(i8 %x)
  %v = shl i32 %x, %n
  %ok = icmp ne i32 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; The mask reaches the i8 sign bit, so sext can produce negative i32
; values. The only sound summary is the unbounded word.
define internal i32 @wide_sign_extend(i8 %x) {
entry:
  %v = and i8 %x, 255
  %w = sext i8 %v to i32
  ret i32 %w
}

define i1 @test_wide_extend(i8 %x) {
entry:
  %n = call i32 @wide_sign_extend(i8 %x)
  %ok = icmp eq i32 %n, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
