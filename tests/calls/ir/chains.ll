; Direct call chains over fixed-width scalars.
define internal i32 @mix(i32 %x, i32 %y) {
entry:
  %a = add i32 %x, %y
  %s = lshr i32 %a, 3
  %r = xor i32 %a, %s
  ret i32 %r
}

define i32 @clamp(i32 %x) {
entry:
  %big = icmp ugt i32 %x, 100
  br i1 %big, label %high, label %done

high:
  %m = call i32 @mix(i32 %x, i32 7)
  br label %done

done:
  %r = phi i32 [ %m, %high ], [ %x, %entry ]
  ret i32 %r
}

define i64 @chain(i32 %x, i32 %y) {
entry:
  %a = call i32 @clamp(i32 %x)
  %b = call i32 @mix(i32 %a, i32 %y)
  %w = zext i32 %b to i64
  ret i64 %w
}

; Pointers are passed on without being accessed.
define ptr @forward(ptr %p, i1 %c) {
entry:
  %q = select i1 %c, ptr %p, ptr null
  ret ptr %q
}

define ptr @relay(ptr %p) {
entry:
  %q = call ptr @forward(ptr %p, i1 true)
  ret ptr %q
}

; A possibly zero divisor keeps this body, and every caller, open.
define i32 @ratio(i32 %x, i32 %y) {
entry:
  %q = udiv i32 %x, %y
  ret i32 %q
}

define i32 @uses_ratio(i32 %x) {
entry:
  %q = call i32 @ratio(i32 100, i32 %x)
  ret i32 %q
}

; Poison from a wrap flag reaches the returned word.
define i32 @flagged(i32 %x) {
entry:
  %a = add nsw i32 %x, 1
  ret i32 %a
}

define i32 @uses_flagged(i32 %x) {
entry:
  %a = call i32 @flagged(i32 %x)
  ret i32 %a
}

define i32 @even(i32 %n) {
entry:
  %r = call i32 @odd(i32 %n)
  ret i32 %r
}

define i32 @odd(i32 %n) {
entry:
  %r = call i32 @even(i32 %n)
  ret i32 %r
}

define weak i32 @replaceable() {
entry:
  ret i32 0
}

define i32 @uses_replaceable() {
entry:
  %r = call i32 @replaceable()
  ret i32 %r
}

define i32 @external(i32 %x) {
entry:
  %r = call i32 @elsewhere(i32 %x)
  ret i32 %r
}

define i32 @dispatch(ptr %f) {
entry:
  %r = call i32 %f()
  ret i32 %r
}

@slot = internal global ptr @replaceable

define i32 @indirect() {
entry:
  %f = load ptr, ptr @slot
  %r = call i32 %f()
  ret i32 %r
}

define i32 @wrong_width(i32 %x) {
entry:
  %r = call i64 @mix(i32 %x, i32 %x)
  %t = trunc i64 %r to i32
  ret i32 %t
}

declare i32 @elsewhere(i32)

define i32 @pick(i8 %k, i32 %x) {
entry:
  switch i8 %k, label %other [
    i8 0, label %zero
    i8 -1, label %last
  ]

zero:
  %m = call i32 @mix(i32 %x, i32 1)
  ret i32 %m

last:
  ret i32 7

other:
  ret i32 %x
}

; One open switch target keeps the whole function open.
define i32 @pick_open(i32 %k) {
entry:
  switch i32 %k, label %fine [
    i32 3, label %trap
  ]

fine:
  ret i32 %k

trap:
  %q = udiv i32 1, %k
  ret i32 %q
}
