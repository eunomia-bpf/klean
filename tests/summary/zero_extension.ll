target datalayout = "e-p:64:64"

; Masked to [0, 127]: just below the i8 sign bit (128).
define internal i8 @below_sign(i8 %x) {
entry:
  %k = and i8 %x, 127
  ret i8 %k
}

; Caller consumes the i16 result of a zext nneg whose source stays
; below the sign bit, so the extension is defined.
define i32 @use_below(i8 %x) {
entry:
  %r = call i8 @below_sign(i8 %x)
  %w = zext nneg i8 %r to i16
  %test = icmp ult i16 %w, 128
  br i1 %test, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}

; Same masked source, extended without nneg: still defined.
define i32 @use_plain(i8 %x) {
entry:
  %r = call i8 @below_sign(i8 %x)
  %w = zext i8 %r to i16
  %test = icmp ult i16 %w, 128
  br i1 %test, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}
