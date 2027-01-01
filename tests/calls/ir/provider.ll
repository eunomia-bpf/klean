; Definitions which other units reach by symbol.
define i32 @twice(i32 %x) {
entry:
  %r = shl i32 %x, 1
  ret i32 %r
}

define internal i32 @step(i32 %x) {
entry:
  %r = add i32 %x, 1
  ret i32 %r
}

define i32 @via_step(i32 %x) {
entry:
  %r = call i32 @step(i32 %x)
  ret i32 %r
}

define weak i32 @soft(i32 %x) {
entry:
  ret i32 %x
}

define i32 @shared(i32 %x) {
entry:
  ret i32 %x
}
