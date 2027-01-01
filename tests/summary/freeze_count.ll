target datalayout = "e-p:64:64"

; The mask bounds the count to 0..15 and freeze keeps that bound while
; guaranteeing a defined result.
define internal i32 @frozen_count(i32 %n) {
entry:
  %masked = and i32 %n, 15
  %frozen = freeze i32 %masked
  ret i32 %frozen
}

; The caller shift is certified only because the callee summary bounds
; the shift count; an unknown count cannot justify the selector.
define i32 @use_frozen_count(i32 %x) {
entry:
  %count = call i32 @frozen_count(i32 %x)
  %v = lshr i32 %x, %count
  %t = icmp ult i32 %v, 20
  br i1 %t, label %small, label %large
small:
  ret i32 1
large:
  ret i32 2
}
