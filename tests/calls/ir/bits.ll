; Flags and shift amounts which the possible bits of the operands justify,
; each next to a variant which can produce poison.
define i32 @low_sum(i32 %x, i32 %y) {
entry:
  %a = and i32 %x, 255
  %b = and i32 %y, 255
  %s = add nuw nsw i32 %a, %b
  %p = mul nuw nsw i32 %s, %a
  ret i32 %p
}

define i32 @open_sum(i32 %x) {
entry:
  %s = add nsw i32 %x, 1
  ret i32 %s
}

define i32 @join(i8 %x, i8 %y) {
entry:
  %a = zext i8 %x to i32
  %b = zext i8 %y to i32
  %h = shl nuw nsw i32 %a, 8
  %o = or disjoint i32 %h, %b
  ret i32 %o
}

define i32 @overlap(i8 %x, i8 %y) {
entry:
  %a = zext i8 %x to i32
  %b = zext i8 %y to i32
  %o = or disjoint i32 %a, %b
  ret i32 %o
}

define i32 @upper(i64 %x) {
entry:
  %h = lshr i64 %x, 32
  %t = trunc nuw i64 %h to i32
  ret i32 %t
}

define i32 @upper_signed(i64 %x) {
entry:
  %h = lshr i64 %x, 32
  %t = trunc nsw i64 %h to i32
  ret i32 %t
}

define i64 @halved(i32 %x) {
entry:
  %h = lshr i32 %x, 1
  %w = zext nneg i32 %h to i64
  ret i64 %w
}

define i64 @widened(i32 %x) {
entry:
  %w = zext nneg i32 %x to i64
  ret i64 %w
}

define i32 @bit(i32 %n) {
entry:
  %k = and i32 %n, 31
  %m = shl nuw i32 1, %k
  ret i32 %m
}

define i32 @bit_signed(i32 %n) {
entry:
  %k = and i32 %n, 31
  %m = shl nsw i32 1, %k
  ret i32 %m
}

define i32 @bit_wide(i32 %n) {
entry:
  %k = and i32 %n, 63
  %m = shl i32 1, %k
  ret i32 %m
}
