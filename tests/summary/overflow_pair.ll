target datalayout = "e-p:64:64"

declare { i8, i1 } @llvm.umul.with.overflow.i8(i8, i8)

; Both inputs are live across the edge solely because of the checked call.
define internal i8 @wrapped_product(i8 %x, i8 %y) {
entry:
  br label %multiply
multiply:
  %pair = call { i8, i1 } @llvm.umul.with.overflow.i8(i8 %x, i8 %y)
  %low = extractvalue { i8, i1 } %pair, 0
  %overflow = extractvalue { i8, i1 } %pair, 1
  br i1 %overflow, label %wrap, label %fit
wrap:
  ret i8 %low
fit:
  ret i8 0
}

define i1 @use_product(i8 %x, i8 %y) {
entry:
  %r = call i8 @wrapped_product(i8 %x, i8 %y)
  %large = icmp ugt i8 %r, 127
  br i1 %large, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
