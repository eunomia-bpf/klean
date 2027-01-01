target datalayout = "e-p:64:64"

declare i8 @llvm.fshl.i8(i8, i8, i8)
declare i8 @llvm.fshr.i8(i8, i8, i8)

; Counts 7 and 8 select the low byte shifted right by one and the high byte.
define internal i8 @left_window(i8 %x) {
entry:
  %bit = and i8 %x, 1
  %amount = add i8 %bit, 7
  %k = call i8 @llvm.fshl.i8(i8 2, i8 10, i8 %amount)
  ret i8 %k
}

define i1 @use_left_window(i8 %x) {
entry:
  %k = call i8 @left_window(i8 %x)
  %q = udiv i8 %x, %k
  %s = shl i8 %q, %k
  %ok = icmp ne i8 %s, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Counts 9 and 10 shift the low byte right by one or two.
define internal i8 @right_window(i8 %x) {
entry:
  %bit = and i8 %x, 1
  %amount = add i8 %bit, 9
  %k = call i8 @llvm.fshr.i8(i8 0, i8 14, i8 %amount)
  ret i8 %k
}

define i1 @use_right_window(i8 %x) {
entry:
  %k = call i8 @right_window(i8 %x)
  %q = udiv i8 %x, %k
  %s = lshr i8 %q, %k
  %ok = icmp ne i8 %s, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
