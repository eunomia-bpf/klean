target datalayout = "e-p:64:64"

declare i16 @llvm.ctpop.i16(i16)

; The mask clears the low bit and the OR forces the top bit and the
; low bit, so the value spans 0x8001..0x80ff. The interval excludes
; 0x8000, so every value has at least two set bits and at most nine.
define internal i16 @count_forced_bits(i16 %x) {
entry:
  %low = and i16 %x, 254
  %bits = or i16 %low, 32769
  %count = call i16 @llvm.ctpop.i16(i16 %bits)
  ret i16 %count
}

define i1 @use_count(i16 %x, i16 %input) {
entry:
  %count = call i16 @count_forced_bits(i16 %input)
  %quotient = udiv i16 %x, %count
  %ok = icmp ne i16 %quotient, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
