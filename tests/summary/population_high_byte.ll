target datalayout = "e-p:64:64"

declare i16 @llvm.ctpop.i16(i16)

; The high byte is all ones and the low byte is free: the value spans
; 0xff00..0xffff, so the count has eight required ones and eight varying
; ones. Both endpoints share the high byte, so [8,16] fixes the low byte.
define internal i16 @count_high_byte(i16 %x) {
entry:
  %low = and i16 %x, 255
  %bits = or i16 %low, -256
  %count = call i16 @llvm.ctpop.i16(i16 %bits)
  ret i16 %count
}

define i1 @use_count(i16 %x, i8 %n) {
entry:
  %count = call i16 @count_high_byte(i16 %x)
  %small = trunc i16 %count to i8
  %q = udiv i8 %n, %small
  %ok = icmp ne i8 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
