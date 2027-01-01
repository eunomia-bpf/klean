target datalayout = "e-p:64:64"

declare i8 @llvm.ctpop.i8(i8)

; The interval [64,127] has one fixed one and six varying bits.
define internal i8 @count_bits(i8 %x) {
entry:
  %low = and i8 %x, 63
  %bits = or i8 %low, 64
  %count = call i8 @llvm.ctpop.i8(i8 %bits)
  ret i8 %count
}

define i1 @use_count(i8 %x, i8 %input) {
entry:
  %count = call i8 @count_bits(i8 %input)
  %quotient = udiv i8 %x, %count
  %shifted = shl i8 %quotient, %count
  %ok = icmp ne i8 %shifted, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Neither 0 nor 255 is in [1,254]. Both exclusions are needed by the caller.
define internal i8 @count_interior(i8 %x) {
entry:
  %low = urem i8 %x, 254
  %bits = add nuw i8 %low, 1
  %count = call i8 @llvm.ctpop.i8(i8 %bits)
  ret i8 %count
}

define i1 @use_interior(i8 %x, i8 %input) {
entry:
  %count = call i8 @count_interior(i8 %input)
  %quotient = udiv i8 %x, %count
  %shifted = shl i8 %quotient, %count
  %ok = icmp ne i8 %shifted, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
