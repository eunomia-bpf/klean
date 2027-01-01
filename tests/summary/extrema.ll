target datalayout = "e-p:64:64"

declare i32 @llvm.umin.i32(i32, i32)
declare i32 @llvm.umax.i32(i32, i32)
declare i32 @llvm.smin.i32(i32, i32)
declare i8 @llvm.umax.i8(i8, i8)
declare i8 @llvm.smax.i8(i8, i8)
declare i8 @llvm.umin.i8(i8, i8)

define internal i32 @clamp_count(i32 %x) {
entry:
  %cap = call i32 @llvm.umin.i32(i32 %x, i32 31)
  %count = call i32 @llvm.umax.i32(i32 1, i32 %cap)
  ret i32 %count
}

define i1 @use_clamped_count(i32 %x, i32 %n) {
entry:
  %k = call i32 @clamp_count(i32 %n)
  %q = udiv i32 %x, %k
  %scaled = shl i32 %q, %k
  %ok = icmp ne i32 %scaled, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

define internal i8 @umin_byte(i8 %x) {
entry:
  %r = call i8 @llvm.umin.i8(i8 %x, i8 128)
  ret i8 %r
}

define internal i8 @umin_byte_rev(i8 %x) {
entry:
  %r = call i8 @llvm.umin.i8(i8 128, i8 %x)
  ret i8 %r
}

; The i8 representation of -128 is a lower bound only for unsigned max.
define internal i8 @high_byte(i8 %x) {
entry:
  %high = call i8 @llvm.umax.i8(i8 %x, i8 -128)
  ret i8 %high
}
