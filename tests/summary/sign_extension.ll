target datalayout = "e-p:64:64"

; Range [1, 8] lies below the i8 sign bit (128), so sext to i32 keeps
; the same numeric bounds: the return promise is Span(1, 8).
define internal i32 @positive_sign_extended(i8 %x) {
entry:
  %v = and i8 %x, 7
  %w = add i8 %v, 1
  %r = sext i8 %w to i32
  ret i32 %r
}

define i1 @shift_by_positive(i8 %x) {
entry:
  %n = call i32 @positive_sign_extended(i8 %x)
  %v = shl i32 1, %n
  %ok = icmp ne i32 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; The masked value spans [0, 255], straddling the sign bit, so sext
; can produce negative i32 values. A promise of Span(0, 255) (as if
; zero-extended) is forged: the honest promise is the full word.
define internal i32 @sign_extended(i8 %x) {
entry:
  %v = and i8 %x, 255
  %r = sext i8 %v to i32
  ret i32 %r
}

define i1 @shift_by_signed(i8 %x) {
entry:
  %n = call i32 @sign_extended(i8 %x)
  %v = shl i32 %n, 1
  %ok = icmp ne i32 %v, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
