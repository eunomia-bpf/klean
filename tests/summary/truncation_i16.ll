; The i32 interval [65545, 65560] has several low bits, but every value
; shares quotient 1 modulo 65536. Truncating to i16 therefore keeps the
; exact interval [9, 24]: nonzero, so a caller may use it as a divisor.
define internal i16 @narrow_to_divisor(i32 %x) {
entry:
  %low = and i32 %x, 15
  %wide = add i32 %low, 65545
  %d = trunc i32 %wide to i16
  ret i16 %d
}

define i1 @divide_by_narrow(i32 %x, i32 %input) {
entry:
  %d = call i16 @narrow_to_divisor(i32 %input)
  %wide = zext i16 %d to i32
  %result = udiv i32 %x, %wide
  %ok = icmp ne i32 %result, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
