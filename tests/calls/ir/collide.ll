; A local name which the imported body also uses for another definition.
declare i32 @via_step(i32)
declare i32 @shared(i32)

define internal i32 @step(i32 %x) {
entry:
  %r = add i32 %x, 2
  ret i32 %r
}

define i32 @collides(i32 %x) {
entry:
  %a = call i32 @step(i32 %x)
  %b = call i32 @via_step(i32 %a)
  ret i32 %b
}

define i32 @uses_shared(i32 %x) {
entry:
  %r = call i32 @shared(i32 %x)
  ret i32 %r
}
