target datalayout = "e-p:64:64"

declare i16 @llvm.bswap.i16(i16)

; The mask keeps a free low byte [0, 255] and the OR sets the high byte
; to 0x01, so the value spans [0x0100, 0x01ff]. Byte swapping moves the
; fixed 0x01 into the low byte, leaving the result in [1, 0xff01].
define internal i16 @swap_fixed_high(i16 %x) {
entry:
  %low = and i16 %x, 255
  %tag = or i16 %low, 256
  %v = call i16 @llvm.bswap.i16(i16 %tag)
  ret i16 %v
}

define i1 @use_swap(i16 %y, i16 %n) {
entry:
  %d = call i16 @swap_fixed_high(i16 %n)
  %q = udiv i16 %y, %d
  %ok = icmp ne i16 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
