target datalayout = "e-p:64:64"

declare i8 @llvm.fshl.i8(i8, i8, i8)
declare i8 @llvm.fshr.i8(i8, i8, i8)
declare i16 @llvm.fshr.i16(i16, i16, i16)

; A count of eight selects the low byte. Ten then shifts left by two.
; The final zero shift must preserve [2,7], even though its bit hull is [0,7].
define internal i8 @left_count(i8 %a, i8 %b) {
entry:
  %hi = and i8 %a, 1
  %lo = or i8 %b, -128
  %amount = call i8 @llvm.fshr.i8(i8 %a, i8 10, i8 8)
  %part = call i8 @llvm.fshl.i8(i8 %hi, i8 %lo, i8 %amount)
  %k = call i8 @llvm.fshl.i8(i8 %part, i8 %b, i8 0)
  ret i8 %k
}

define i1 @use_left(i8 %a, i8 %b) {
entry:
  %k = call i8 @left_count(i8 %a, i8 %b)
  %q = udiv i8 %a, %k
  %s = shl i8 %q, %k
  %ok = icmp ne i8 %s, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; The low bit of the high half becomes bit three of the result.
define internal i16 @right_count(i16 %x) {
entry:
  %k = call i16 @llvm.fshr.i16(i16 1, i16 %x, i16 13)
  ret i16 %k
}

define i1 @use_right(i16 %x) {
entry:
  %k = call i16 @right_count(i16 %x)
  %q = udiv i16 %x, %k
  %s = lshr i16 %q, %k
  %ok = icmp ne i16 %s, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
