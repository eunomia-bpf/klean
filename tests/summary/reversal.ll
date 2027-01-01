target datalayout = "e-p:64:64"

declare i8 @llvm.bitreverse.i8(i8)
declare i16 @llvm.bswap.i16(i16)

; [128, 191] reverses to odd bytes in [1, 253].
define internal i8 @reverse_prefix(i8 %x) {
entry:
  %low = and i8 %x, 63
  %tag = or i8 %low, 128
  %v = call i8 @llvm.bitreverse.i8(i8 %tag)
  ret i8 %v
}

define i1 @use_reverse(i8 %x, i8 %y) {
entry:
  %d = call i8 @reverse_prefix(i8 %x)
  %q = udiv i8 %y, %d
  %ok = icmp ne i8 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; [0x0100, 0x01ff] swaps to [0x0001, 0xff01].
define internal i16 @swap_prefix(i16 %x) {
entry:
  %low = and i16 %x, 255
  %tag = or i16 %low, 256
  br label %swap
swap:
  %v = call i16 @llvm.bswap.i16(i16 %tag)
  ret i16 %v
}

define i1 @use_swap(i16 %x, i16 %y) {
entry:
  %d = call i16 @swap_prefix(i16 %x)
  %q = urem i16 %y, %d
  %ok = icmp ne i16 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
