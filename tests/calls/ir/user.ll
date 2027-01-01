; Calls which leave the unit.
declare i32 @twice(i32)
declare i32 @via_step(i32)
declare i32 @soft(i32)

define i32 @uses_twice(i32 %x) {
entry:
  %r = call i32 @twice(i32 %x)
  ret i32 %r
}

define i32 @outer(i32 %x) {
entry:
  %r = call i32 @uses_twice(i32 %x)
  ret i32 %r
}

define i32 @uses_via(i32 %x) {
entry:
  %r = call i32 @via_step(i32 %x)
  ret i32 %r
}

; A replaceable definition is never bound.
define i32 @uses_soft(i32 %x) {
entry:
  %r = call i32 @soft(i32 %x)
  ret i32 %r
}
