target datalayout = "e-p:64:64"

declare i16 @llvm.fshr.i16(i16, i16, i16)

; A count of 32 is a multiple of the 16-bit width, so the funnel right
; shift selects the low operand unchanged. The high operand spans
; [256, 511] and the low operand spans [16, 23]; the two spans are
; distinct and the low span is nonzero, so the return is a divisor.
define internal i16 @funnel_multiple(i16 %a, i16 %b) {
entry:
  %hi_low = and i16 %a, 255
  %hi = or i16 %hi_low, 256
  %lo_low = and i16 %b, 7
  %lo = or i16 %lo_low, 16
  %k = call i16 @llvm.fshr.i16(i16 %hi, i16 %lo, i16 32)
  ret i16 %k
}

define i1 @use_funnel_multiple(i16 %x, i16 %a, i16 %b) {
entry:
  %k = call i16 @funnel_multiple(i16 %a, i16 %b)
  %q = udiv i16 %x, %k
  %ok = icmp ne i16 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
