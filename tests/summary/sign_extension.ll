target datalayout = "e-p:64:64"

; Source range stays below the i8 sign bit: sext to i32 is 0..127.
define internal i32 @positive_widen(i8 %x) {
entry:
  %m = and i8 %x, 127
  %v = sext i8 %m to i32
  ret i32 %v
}

define i1 @test_positive_widen(i8 %x) {
entry:
  %n = call i32 @positive_widen(i8 %x)
  %ok = icmp eq i32 %n, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Unmasked source can be negative: sext to i32 spans the full word
; (negative values are the high 32-bit words), not 0..255.
define internal i32 @negative_widen(i8 %x) {
entry:
  %v = sext i8 %x to i32
  ret i32 %v
}

define i1 @test_negative_widen(i8 %x) {
entry:
  %n = call i32 @negative_widen(i8 %x)
  %ok = icmp eq i32 %n, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
