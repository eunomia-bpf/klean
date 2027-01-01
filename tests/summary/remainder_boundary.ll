target datalayout = "e-p:64:64"

; Dividend interval [1,8].
define internal i32 @bounded(i32 %x) {
entry:
  %m = and i32 %x, 7
  %v = add nuw i32 %m, 1
  ret i32 %v
}

; Every possible divisor is above the dividend upper bound 8, so the
; remainder keeps the interval [1,8].
define internal i32 @below_divisor(i32 %x, i1 %pick) {
entry:
  %n = call i32 @bounded(i32 %x)
  %d = select i1 %pick, i32 9, i32 10
  %r = urem i32 %n, %d
  ret i32 %r
}

; The caller needs the positive lower bound: a zero remainder would
; zero the divisor.
define i32 @use_below(i32 %x, i1 %pick) {
entry:
  %r = call i32 @below_divisor(i32 %x, i1 %pick)
  %q = udiv i32 %x, %r
  %ok = icmp eq i32 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 2
}

; The divisor 8 equals the dividend upper bound, so a zero remainder is
; reachable at equality and the positive promise must be withheld.
define internal i32 @at_divisor(i32 %x, i1 %pick) {
entry:
  %n = call i32 @bounded(i32 %x)
  %d = select i1 %pick, i32 8, i32 10
  %r = urem i32 %n, %d
  ret i32 %r
}

define i32 @use_at(i32 %x, i1 %pick) {
entry:
  %r = call i32 @at_divisor(i32 %x, i1 %pick)
  %q = udiv i32 %x, %r
  %ok = icmp eq i32 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 2
}
