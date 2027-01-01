target datalayout = "e-p:64:64"

; Masked i8 input just below the sign bit: [0, 126].
define internal i8 @below_sign(i8 %x) {
entry:
  %m = and i8 %x, 126
  ret i8 %m
}

define i1 @shift_below_sign(i8 %x) {
entry:
  %z = call i8 @below_sign(i8 %x)
  %w = zext nneg i8 %z to i16
  %ok = icmp ult i16 %w, 128
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
