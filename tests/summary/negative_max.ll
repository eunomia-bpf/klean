target datalayout = "e-p:64:64"

declare i8 @llvm.smax.i8(i8, i8)
declare i8 @llvm.umax.i8(i8, i8)

; The masked offset is [0,7], so shifting it down by eight lands wholly
; on the negative side: [-8,-1] encodes as [248,255]. Clamping below at
; minus four yields [-4,-1] (unsigned [252,255]).
define internal i8 @negative_clamp(i8 %x) {
entry:
  %low = and i8 %x, 7
  %neg = add i8 %low, -8
  %clamped = call i8 @llvm.smax.i8(i8 %neg, i8 -4)
  ret i8 %clamped
}

define i1 @use_negative_clamp(i8 %x) {
entry:
  %c = call i8 @negative_clamp(i8 %x)
  %n = sub nuw i8 %c, 251
  %a = shl i8 1, %n
  %b = udiv i8 %a, %n
  %ok = icmp eq i8 %b, 0
  br i1 %ok, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}

; A full-width span crosses the sign bit. Signed max against minus four
; keeps the whole word, while unsigned max keeps the high bytes.
define internal i8 @crossing_max(i8 %x) {
entry:
  %span = and i8 %x, 255
  %m = call i8 @llvm.smax.i8(i8 %span, i8 -4)
  ret i8 %m
}
