target datalayout = "e-p:64:64"

define internal i8 @narrow_count(i16 %x) {
entry:
  %bounded = and i16 %x, 7
  %count = trunc nuw nsw i16 %bounded to i8
  ret i8 %count
}

define i1 @shift_by_count(i8 %x, i16 %input) {
entry:
  %count = call i8 @narrow_count(i16 %input)
  %result = shl i8 %x, %count
  %ok = icmp ne i8 %result, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; -128 through -121 become the unsigned divisors 128 through 135.
define internal i8 @narrow_negative(i16 %x) {
entry:
  %low = and i16 %x, 7
  %negative = add nsw i16 %low, -128
  %d = trunc nsw i16 %negative to i8
  ret i8 %d
}

define i1 @divide_by_negative(i8 %x, i16 %input) {
entry:
  %d = call i8 @narrow_negative(i16 %input)
  %result = udiv i8 %x, %d
  %ok = icmp ne i8 %result, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; The upper endpoint fits unsigned i8 but overflows signed i8.
define internal i8 @narrow_unsigned(i16 %x) {
entry:
  %low = and i16 %x, 7
  %positive = add nuw i16 %low, 248
  %d = trunc nuw i16 %positive to i8
  ret i8 %d
}

define i1 @divide_by_unsigned(i8 %x, i16 %input) {
entry:
  %d = call i8 @narrow_unsigned(i16 %input)
  %result = urem i8 %x, %d
  %ok = icmp ne i8 %result, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; The result wraps from 255 to 0. Only the full i8 interval is safe.
define internal i8 @narrow_wrapping(i16 %x) {
entry:
  %low = and i16 %x, 1
  %wide = add i16 %low, 255
  %d = trunc i16 %wide to i8
  ret i8 %d
}
