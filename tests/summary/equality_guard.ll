target datalayout = "e-p:64:64"

; Only the zero path can add seven. The other path excludes zero.
define internal i8 @nonzero_count(i8 %x) {
entry:
  %n = and i8 %x, 7
  %zero = icmp eq i8 %n, 0
  br i1 %zero, label %adjust, label %keep
adjust:
  %a = add nuw i8 %n, 7
  ret i8 %a
keep:
  ret i8 %n
}

; The divisor needs the lower bound and the shift needs the upper bound.
define i1 @use_count(i8 %x) {
entry:
  %d = call i8 @nonzero_count(i8 %x)
  %q = udiv i8 %x, %d
  %s = shl i8 %q, %d
  %ok = icmp ne i8 %s, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

define i8 @split_range(i8 %x) {
entry:
  %n = and i8 %x, 255
  %different = icmp ne i8 -1, %n
  br i1 %different, label %yes, label %no
yes:
  ret i8 %n
no:
  ret i8 %n
}
