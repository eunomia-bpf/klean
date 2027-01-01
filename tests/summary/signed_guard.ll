target datalayout = "e-p:64:64"

; The original unsigned span covers both signs. Only negative inputs
; survive unchanged, so every return is a nonzero unsigned divisor.
define internal i8 @negative_or_default(i8 %x) {
entry:
  %n = and i8 %x, 255
  %neg = icmp slt i8 %n, 0
  br i1 %neg, label %keep, label %fallback
keep:
  ret i8 %n
fallback:
  ret i8 -1
}

define i1 @use_negative(i8 %x) {
entry:
  %d = call i8 @negative_or_default(i8 %x)
  %q = udiv i8 %x, %d
  %ok = icmp ne i8 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

define i8 @split_signs(i8 %x) {
entry:
  %n = and i8 %x, 255
  %in = icmp sle i8 %n, -8
  br i1 %in, label %yes, label %no
yes:
  ret i8 %n
no:
  ret i8 %n
}

; A reversed comparison gives a small count on the true edge and
; a nonzero divisor on the false edge.
define i1 @signed_operations(i8 %x) {
entry:
  %n = and i8 %x, 127
  %small = icmp sgt i8 8, %n
  br i1 %small, label %shift, label %divide
shift:
  %s = shl i8 1, %n
  br label %join
divide:
  %q = udiv i8 %x, %n
  br label %join
join:
  %r = phi i8 [ %s, %shift ], [ %q, %divide ]
  %ok = icmp ne i8 %r, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
