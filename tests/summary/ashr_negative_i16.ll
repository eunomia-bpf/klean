; [-300,-45] shifted arithmetically by 0..15 gives [-300,-1],
; encoded as [65236,65535]. The count mask includes 15, the largest
; legal i16 shift count, and every smaller count.
define i16 @negative_shift_i16(i16 %x, i16 %k) {
entry:
  %offset = and i16 %x, 255
  %neg = add i16 %offset, -300
  %count = and i16 %k, 15
  %result = ashr i16 %neg, %count
  ret i16 %result
}

define i1 @use_negative_shift_i16(i16 %x, i16 %k) {
entry:
  %v = call i16 @negative_shift_i16(i16 %x, i16 %k)
  %q = udiv i16 %x, %v
  %c = icmp eq i16 %q, 0
  br i1 %c, label %yes, label %no
yes:
  ret i1 true
no:
  ret i1 false
}
