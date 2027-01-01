target datalayout = "e-p:64:64"

; The false edge includes equality with the masked i8 literal 248.
define internal i8 @guarded_divisor(i8 %x) {
entry:
  %d = and i8 %x, 255
  %other = icmp eq i8 %x, 1
  %small = icmp ult i8 %d, -8
  br i1 %small, label %fallback, label %keep
fallback:
  br label %join
keep:
  br label %join
join:
  %result = phi i8 [ 250, %fallback ], [ %d, %keep ]
  ret i8 %result
}

define i1 @use_guarded_divisor(i8 %x) {
entry:
  %d = call i8 @guarded_divisor(i8 %x)
  %q = udiv i8 %x, %d
  %ok = icmp ne i8 %q, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; Both paths need their own bound before joining.
define i1 @guarded_operations(i8 %x) {
entry:
  %n = and i8 %x, 15
  %small = icmp ult i8 %n, 8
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

; Both successors use %n, including the infeasible edge at an extreme.
define i8 @guard_limits(i8 %x) {
entry:
  %n = and i8 %x, 255
  %in = icmp ule i8 %n, -1
  br i1 %in, label %yes, label %no
yes:
  ret i8 %n
no:
  ret i8 %n
}
