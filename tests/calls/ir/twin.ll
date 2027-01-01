; A second external definition makes the symbol ambiguous.
define i32 @shared(i32 %x) {
entry:
  %r = add i32 %x, 1
  ret i32 %r
}
