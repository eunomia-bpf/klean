target datalayout = "e-p:64:64"

declare i32 @llvm.bswap.i32(i32)

; The top byte is all ones while the three low bytes are free: the value
; spans 0x01000000..0x01ffffff. After a byte swap the low byte stays
; 0x01, so the result is always nonzero and lies in [1, 0xffffff01].
define internal i32 @swap_fixed_low(i32 %x) {
entry:
  %low = and i32 %x, 16777215
  %tag = or i32 %low, 16777216
  %v = call i32 @llvm.bswap.i32(i32 %tag)
  ret i32 %v
}

define i1 @use_swap(i32 %y, i32 %n) {
entry:
  %d = call i32 @swap_fixed_low(i32 %n)
  %q = udiv i32 %y, %d
  %ok = icmp ne i32 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
